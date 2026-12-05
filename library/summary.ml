(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

module Dyn = Dyn.Make ()

module Stage = struct

type t = Synterp | Interp

let equal x y =
  match x, y with
  | Synterp, Synterp -> true
  | Synterp, Interp -> false
  | Interp, Interp -> true
  | Interp, Synterp -> false

end

type 'a summary_declaration = {
  stage : Stage.t;
  freeze_function : unit -> 'a;
  unfreeze_function : 'a -> unit;
  init_function : unit -> unit }

module Decl = struct type 'a t = 'a summary_declaration end
module DynMap = Dyn.Map(Decl)

module MarshMap = Dyn.Map(struct type 'a t = 'a -> 'a end)

type ml_modules = string list

type any_decl = AnyDecl : 'a Dyn.tag * 'a summary_declaration -> any_decl

(** The summaries of a given stage. To make freezing and unfreezing cheap, we
    keep a cached array view of the declarations, sorted by tag. Frozen states
    are arrays of values in the same order. *)
type registry = {
  mutable decls : DynMap.t;
  mutable marsh : MarshMap.t;
  mutable view : (Dyn.any array * any_decl array) option;
}

let make_registry () = { decls = DynMap.empty; marsh = MarshMap.empty; view = None }

let sum_mod : ml_modules summary_declaration option ref = ref None
let sum_synterp = make_registry ()
let sum_interp = make_registry ()

let get_view reg = match reg.view with
| Some v -> v
| None ->
  (* DynMap iterates in increasing tag order *)
  let fold (DynMap.Any (tag, decl)) (tags, decls) =
    (Dyn.Any tag :: tags, AnyDecl (tag, decl) :: decls)
  in
  let tags, decls = DynMap.fold fold reg.decls ([], []) in
  let v = (Array.of_list (List.rev tags), Array.of_list (List.rev decls)) in
  let () = reg.view <- Some v in
  v

let mangle id = id ^ "-SUMMARY"

let declare_ml_modules_summary decl =
  sum_mod := Some decl

let check_name sumname = match Dyn.name sumname with
| None -> ()
| Some (Dyn.Any t) ->
  CErrors.anomaly ~label:"Summary.declare_summary"
    Pp.(str "Colliding summary names: " ++ str sumname
      ++ str " vs. " ++ str (Dyn.repr t) ++ str ".")

let declare_summary_tag sumname ?make_marshallable decl =
  let () = check_name (mangle sumname) in
  let tag = Dyn.create (mangle sumname) in
  let reg = match decl.stage with
    | Synterp -> sum_synterp
    | Interp -> sum_interp
  in
  let () = reg.decls <- DynMap.add tag decl reg.decls in
  let () = make_marshallable |> Option.iter (fun f ->
      reg.marsh <- MarshMap.add tag f reg.marsh)
  in
  let () = reg.view <- None in
  tag

let declare_summary sumname ?make_marshallable decl =
  ignore(declare_summary_tag sumname ?make_marshallable decl)

module Frozen :
sig
  type t
  val empty : t
  val freeze : registry -> t
  val unfreeze : partial:bool -> registry -> t -> unit
  val make_marshallable : registry -> t -> t
  val find : 'a Dyn.tag -> t -> 'a
  val mem : 'a Dyn.tag -> t -> bool
  val add : 'a Dyn.tag -> 'a -> t -> t
  val remove : 'a Dyn.tag -> t -> t
end =
struct
  (** [tags] is sorted, and [vals.(i)] is the value for [tags.(i)]. The [tags]
      array is typically physically shared with the registry view, which gives
      a fast path when unfreezing. *)
  type t = { tags : Dyn.any array; vals : Obj.t array }

  let empty = { tags = [||]; vals = [||] }

  (* Do not use Array.map / Array.init on Obj.t, as they may create a flat
     float array. *)
  let make_vals n = Array.make n (Obj.repr 0)

  let index (type a) (tag : a Dyn.tag) tags =
    let rec search lo hi =
      if hi <= lo then -1
      else
        let mid = lo + (hi - lo) / 2 in
        let Dyn.Any t = Array.unsafe_get tags mid in
        let c = Dyn.compare tag t in
        if c = 0 then mid
        else if c < 0 then search lo mid
        else search (mid + 1) hi
    in
    search 0 (Array.length tags)

  let freeze reg =
    let tags, decls = get_view reg in
    let vals = make_vals (Array.length decls) in
    for i = 0 to Array.length decls - 1 do
      let AnyDecl (_, decl) = Array.unsafe_get decls i in
      Array.unsafe_set vals i (Obj.repr (decl.freeze_function ()))
    done;
    { tags; vals }

  let warn_summary_out_of_scope =
    CWarnings.create ~name:"summary-out-of-scope" ~default:Disabled Pp.(fun name ->
        str "A Rocq plugin was loaded inside a local scope (such as a Section)." ++ spc() ++
        str "It is recommended to load plugins at the start of the file." ++ spc() ++
        str "Summary entry: " ++ str name)

  let unfreeze ~partial reg fz =
    (* We must be independent on the order of the declarations! *)
    let tags, decls = get_view reg in
    if tags == fz.tags then
      for i = 0 to Array.length decls - 1 do
        let AnyDecl (_, decl) = Array.unsafe_get decls i in
        decl.unfreeze_function (Obj.obj (Array.unsafe_get fz.vals i))
      done
    else
      let ufz (AnyDecl (tag, decl)) =
        let i = index tag fz.tags in
        if 0 <= i then decl.unfreeze_function (Obj.obj fz.vals.(i))
        else if not partial then begin
          warn_summary_out_of_scope (Dyn.repr tag);
          decl.init_function ()
        end
      in
      Array.iter ufz decls

  let make_marshallable reg fz =
    let vals = make_vals (Array.length fz.vals) in
    for i = 0 to Array.length fz.vals - 1 do
      let Dyn.Any tag = fz.tags.(i) in
      let v = fz.vals.(i) in
      let v = match MarshMap.find tag reg.marsh with
      | exception Not_found -> v
      | f -> Obj.repr (f (Obj.obj v))
      in
      vals.(i) <- v
    done;
    { tags = fz.tags; vals }

  let find tag fz =
    let i = index tag fz.tags in
    if i < 0 then raise Not_found
    else Obj.obj fz.vals.(i)

  let mem tag fz = 0 <= index tag fz.tags

  let add tag v fz =
    let i = index tag fz.tags in
    if 0 <= i then
      let vals = Array.copy fz.vals in
      let () = vals.(i) <- Obj.repr v in
      { tags = fz.tags; vals }
    else
      let n = Array.length fz.tags in
      (* insertion point *)
      let rec pos j =
        if j < n then
          let Dyn.Any t = fz.tags.(j) in
          if Dyn.compare tag t < 0 then j else pos (j + 1)
        else n
      in
      let p = pos 0 in
      let tags = Array.make (n + 1) (Dyn.Any tag) in
      let vals = make_vals (n + 1) in
      Array.blit fz.tags 0 tags 0 p;
      Array.blit fz.vals 0 vals 0 p;
      vals.(p) <- Obj.repr v;
      Array.blit fz.tags p tags (p + 1) (n - p);
      Array.blit fz.vals p vals (p + 1) (n - p);
      { tags; vals }

  let remove tag fz =
    let i = index tag fz.tags in
    if i < 0 then fz
    else
      let n = Array.length fz.tags in
      let tags = Array.make (n - 1) (Dyn.Any tag) in
      let vals = make_vals (n - 1) in
      Array.blit fz.tags 0 tags 0 i;
      Array.blit fz.vals 0 vals 0 i;
      Array.blit fz.tags (i + 1) tags i (n - i - 1);
      Array.blit fz.vals (i + 1) vals i (n - i - 1);
      { tags; vals }

end

module type FrozenStage = sig

  (** The type [frozen] is a snapshot of the states of all the registered
      tables of the system. *)

  type frozen

  val empty_frozen : frozen
  val freeze_summaries : unit -> frozen
  val make_marshallable : frozen -> frozen
  val unfreeze_summaries : ?partial:bool -> frozen -> unit
  val init_summaries : unit -> unit
  val project_from_summary : frozen -> 'a Dyn.tag -> 'a

end

let init_summaries reg =
  DynMap.iter (fun (DynMap.Any (_, decl)) -> decl.init_function ()) reg.decls

module Synterp = struct

  type frozen =
    {
        summaries : Frozen.t;
        (** Ordered list w.r.t. the first component. *)
        ml_module : ml_modules option;
        (** Special handling of the ml_module summary. *)
    }

  let empty_frozen = { summaries = Frozen.empty; ml_module = None }

  let freeze_summaries () =
    let summaries = Frozen.freeze sum_synterp in
    { summaries; ml_module = Option.map (fun decl -> decl.freeze_function ()) !sum_mod }

  let make_marshallable { summaries; ml_module } =
    { summaries = Frozen.make_marshallable sum_synterp summaries;
      ml_module }

  let unfreeze_summaries ?(partial=false) { summaries; ml_module } =
    (* The unfreezing of [ml_modules_summary] has to be anticipated since it
    * may modify the content of [summaries] by loading new ML modules *)
    begin match !sum_mod with
    | None -> CErrors.anomaly Pp.(str "Undeclared ML-MODULES summary.")
    | Some decl -> Option.iter decl.unfreeze_function ml_module
    end;
    Frozen.unfreeze ~partial sum_synterp summaries

  let init_summaries () =
    init_summaries sum_synterp

  (** Summary projection *)
  let project_from_summary { summaries; _ } tag =
    Frozen.find tag summaries

end

module Interp = struct

type frozen = Frozen.t

let empty_frozen = Frozen.empty

  let freeze_summaries () =
    Frozen.freeze sum_interp

  let make_marshallable summaries = Frozen.make_marshallable sum_interp summaries

  let unfreeze_summaries ?(partial=false) summaries =
    Frozen.unfreeze ~partial sum_interp summaries

  let init_summaries () =
    init_summaries sum_interp

  (** Summary projection *)
  let project_from_summary summaries tag =
    Frozen.find tag summaries

  let modify_summary summaries tag v =
    let () = assert (Frozen.mem tag summaries) in
    Frozen.add tag v summaries

  let remove_from_summary summaries tag =
    let () = assert (Frozen.mem tag summaries) in
    Frozen.remove tag summaries

end

(** For global tables registered statically before the end of rocq repl
    launch, the following empty [init_function] could be used. *)

let nop () = ()

(** All-in-one reference declaration + registration *)

module Ref =
struct
  type 'a t = 'a ref
  let get = (!)
  let set = (:=)
  let (!) = get
  let (:=) = set
end

let ref_tag ?(stage=Stage.Interp) ~name x =
  let r = ref x in
  let tag = declare_summary_tag name
    { stage;
      freeze_function = (fun () -> !r);
      unfreeze_function = ((:=) r);
      init_function = (fun () -> r := x) } in
  r, tag

let local_ref ?(stage=Stage.Interp) ~name x =
  let r = ref x in
  let () = declare_summary name
      ~make_marshallable:(fun _ -> None)
      { stage;
        freeze_function = (fun () -> Some !r);
        unfreeze_function = (function Some v -> r := v | None -> r := x);
        init_function = (fun () -> r := x); }
  in
  r

let ref ?(stage=Stage.Interp) ~name x =
  fst @@ ref_tag ~stage ~name x

(** Observables *)
module type OBSERVABLE =
sig
  type token
  type value

  val register : name:string -> ?override:bool -> value -> token

  val activate : token -> unit
  val deactivate : token -> unit

  val is_active : token -> bool
end

module type OBSERVABLE_USER =
sig
  include OBSERVABLE

  val all_active : unit -> (string * value) list
end

module MakeObservable
    (Obs : sig
       type value
       val stage : Stage.t
       val local : bool
       val name : string
     end) : OBSERVABLE_USER with type value = Obs.value =
struct
  type token = string
  type value = Obs.value
  type observer = Normal of token list Ref.t | Local of token list ref

  let observers = Stdlib.ref CString.Map.empty
  let active_observers : observer =
    if Obs.local then Local (local_ref ~stage:Obs.stage ~name:Obs.name [])
    else Normal (ref ~stage:Obs.stage ~name:Obs.name [])

  let register ~name ?(override=false) value : token =
    if not override && CString.Map.mem name !observers then
      CErrors.anomaly Pp.(str Obs.name ++ str " observer " ++
                          str name ++ str " already exists")
    else
      observers := CString.Map.add name value !observers ;
    name

  let get_active_observers () = match active_observers with
  | Local active_observers -> !active_observers
  | Normal active_observers -> Ref.get active_observers

  let remove name =
    Util.List.remove String.equal name (get_active_observers ())

  let activate name : unit =
    assert (CString.Map.mem name !observers);
    match active_observers with
    | Local active_observers -> active_observers := name :: remove name
    | Normal active_observers -> Ref.set active_observers (name :: remove name)

  let deactivate name : unit = match active_observers with
  | Local active_observers -> active_observers := remove name
  | Normal active_observers -> Ref.set active_observers (remove name)

  let is_active tkn = List.mem tkn (get_active_observers ())

  let all_active () : (token * value) list =
    List.map (fun k -> k, CString.Map.get k !observers) (get_active_observers ())
end


let dump = Dyn.dump
