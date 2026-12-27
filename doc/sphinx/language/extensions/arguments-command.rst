.. _ArgumentsCommand:

Setting properties of a function's arguments
++++++++++++++++++++++++++++++++++++++++++++

.. cmd:: Arguments @reference {* @arg_specs } {* , {* @implicits_alt } } {? : {+, @args_modifier } }

   .. insertprodn arg_specs args_modifier

   .. prodn::
      arg_specs ::= @argument_spec
      | /
      | &
      | ?
      | ( {+ @argument_spec } ) {* @scope_delimiter }
      | [ {+ @argument_spec } ] {* @scope_delimiter }
      | %{ {+ @argument_spec } %} {* @scope_delimiter }
      argument_spec ::= {? ! } @name {* @scope_delimiter }
      implicits_alt ::= @name
      | [ {+ @name } ]
      | %{ {+ @name } %}
      args_modifier ::= simpl nomatch
      | simpl never
      | clear simpl
      | default implicits
      | clear implicits
      | clear scopes
      | clear bidirectionality hint
      | clear typeclass trigger
      | rename
      | assert
      | extra scopes
      | clear scopes and implicits
      | clear implicits and scopes

   Specifies properties of the arguments of a function after the function has already
   been defined.  It gives fine-grained
   control over the elaboration process (i.e. the translation of Gallina language
   extensions into the core language used by the kernel).  The command's effects include:

   * Making arguments implicit. Afterward, :term:`implicit arguments <implicit argument>`
     must be omitted in any expression that applies :token:`reference`.
   * Declaring that some arguments of a given function should
     be interpreted in a given :term:`notation scope`.
   * Affecting when the :tacn:`simpl` and :tacn:`cbn` tactics unfold the function.
     See :ref:`Args_effect_on_unfolding`.
   * Providing bidirectionality hints.  See :ref:`bidirectionality_hints`.
   * Declaring typeclass triggers.  See :ref:`typeclass_triggers`.

   This command supports the :attr:`local` and :attr:`global` attributes.
   Default behavior is to limit the effect to the current section but also to
   extend their effect outside the current module or library file.
   Applying :attr:`local` limits the effect of the command to the current module if
   it's not in a section.  Applying :attr:`global` within a section extends the
   effect outside the current sections and current module in which the command appears.

      `/`
         the function will be unfolded only if it's applied to at least the
         arguments appearing before the `/`.  See :ref:`Args_effect_on_unfolding`.

         .. exn:: The / modifier may only occur once.
            :undocumented:

      `&`
         tells the type checking algorithm to first type check the arguments
         before the `&` and then to propagate information from that typing context
         to type check the remaining arguments. See :ref:`bidirectionality_hints`.

         .. exn:: The & modifier may only occur once.
            :undocumented:

      `?`
         is a typeclass trigger: when the type checking algorithm reaches it,
         it solves the typeclass constraints occurring in the arguments on its
         left before type checking the arguments on its right.
         See :ref:`typeclass_triggers`.

         .. exn:: The ? modifier may only occur once.
            :undocumented:

         .. exn:: The ? modifier cannot be put before the first argument.

            There is nothing on the left of the trigger to solve.

      :n:`( {+ @argument_spec } ) {* @scope_delimiter }`
         :n:`(@name__1 @name__2 ...){* @scope_delimiter }` is shorthand for
         :n:`@name__1{* @scope_delimiter } @name__2{* @scope_delimiter } ...`

      :n:`[ {+ @argument_spec } ] {* @scope_delimiter }`
         declares the enclosed names as implicit, non-maximally inserted.
         :n:`[@name__1 @name__2 ... ]{* @scope_delimiter }` is equivalent to
         :n:`[@name__1]{* @scope_delimiter } [@name__2]{* @scope_delimiter } ...`

      :n:`%{ {+ @argument_spec } %} {* @scope_delimiter }`
         declares the enclosed names as implicit, maximally inserted.
         :n:`%{@name__1 @name__2 ... %}{* @scope_delimiter }` is equivalent to
         :n:`%{@name__1%}{* @scope_delimiter } %{@name__2%}{* @scope_delimiter } ...`

      `!`
         the function will be unfolded only if all the arguments marked with `!`
         evaluate to constructors.  See :ref:`Args_effect_on_unfolding`.

      :n:`@name {* @scope_delimiter }`
         a *formal parameter* of the function :n:`@reference` (i.e.
         the parameter name used in the function definition).  Unless `rename` is specified,
         the list of :n:`@name`\s must be a prefix of the formal parameters, including all implicit
         arguments.  `_` can be used to skip over a formal parameter.
         This construct declares :n:`@name` as
         non-implicit if `clear implicits` is specified or any
         other :n:`@name` in the :cmd:`Arguments` command is declared implicit.
         :token:`scope_delimiter` can be either scope names or their delimiting
         keys. When multiple scopes are present, notations are interpreted in the
         leftmost scope containing them. See :ref:`binding_to_scope`.

         .. exn:: To rename arguments the 'rename' flag must be specified.
            :undocumented:

         .. exn:: Flag 'rename' expected to rename @name into @name.
            :undocumented:

         .. exn:: Arguments of section variables such as @name may not be renamed.
            :undocumented:

      `clear implicits`
         makes all implicit arguments into explicit arguments

         .. exn:: The 'clear implicits' flag must be omitted if implicit annotations are given.
            :undocumented:

      `default implicits`
         automatically determine the implicit arguments of the object.
         See :ref:`auto_decl_implicit_args`.

         .. exn:: The 'default implicits' flag is incompatible with implicit annotations.
            :undocumented:

      `rename`
         rename implicit arguments for the object.  See the example :ref:`here <renaming_implicit_arguments>`.
      `assert`
         assert that the object has the expected number of arguments with the
         expected names.  See the example here: :ref:`renaming_implicit_arguments`.

         .. warn:: This command is just asserting the names of arguments of @qualid. If this is what you want, add ': assert' to silence the warning. If you want to clear implicit arguments, add ': clear implicits'. If you want to clear notation scopes, add ': clear scopes'
            :name: arguments-assert
            :undocumented:

      `clear scopes`
         clears argument scopes of :n:`@reference`
      `extra scopes`
         defines extra argument scopes, to be used in case of coercion to ``Funclass``
         (see :ref:`coercions`) or with a computed type.
      `simpl nomatch`
         prevents performing a simplification step for :n:`@reference`
         that would expose a match construct in the head position.  See :ref:`Args_effect_on_unfolding`.
      `simpl never`
         prevents performing a simplification step for :n:`@reference`.  See :ref:`Args_effect_on_unfolding`.
      `clear simpl`
         resets the modifications made to the simplification steps,
         i.e., cancels all previous `simpl never`, `simpl nomatch`, `/` and `!`.

      `clear bidirectionality hint`
         removes the bidirectionality hint, the `&`

      `clear typeclass trigger`
         removes the typeclass trigger

      :n:`@implicits_alt`
         use to specify alternative implicit argument declarations
         for functions that can only be
         applied to a fixed number of arguments (excluding, for instance,
         functions whose type is polymorphic).
         For parsing, the longest list of implicit arguments matching the function application
         is used to select which implicit arguments are inserted.
         For printing, the alternative with the most implicit arguments is used; the
         implict arguments will be omitted if :flag:`Printing Implicit` is not set.
         See the example :ref:`here<example_more_implicits>`.

         .. todo the above feature seems a bit unnatural and doesn't play well with partial
            application.  See https://github.com/rocq-prover/rocq/pull/11718#discussion_r408841762

   Use :cmd:`About` to view the current implicit arguments setting for a :token:`reference`.

   Or use the :cmd:`Print Implicit` command to see the implicit arguments
   of an object (see :ref:`displaying-implicit-args`).

Manual declaration of implicit arguments
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

.. example::

   .. rocqtop:: reset all

      Inductive list (A : Type) : Type :=
      | nil : list A
      | cons : A -> list A -> list A.

      Check (cons nat 3 (nil nat)).

      Arguments cons [A] _ _.

      Arguments nil {A}.

      Check (cons 3 nil).

      Fixpoint map (A B : Type) (f : A -> B) (l : list A) : list B :=
        match l with nil => nil | cons a t => cons (f a) (map A B f t) end.

      Fixpoint length (A : Type) (l : list A) : nat :=
        match l with nil => 0 | cons _ m => S (length A m) end.

      Arguments map [A B] f l.

      Arguments length {A} l. (* A has to be maximally inserted *)

      Check (fun l:list (list nat) => map length l).

.. _example_more_implicits:

.. example:: Multiple alternatives with :n:`@implicits_alt`

   .. rocqtop:: all

      Arguments map [A B] f l, [A] B f l, A B f l.

      Check (fun l => map length l = map (list nat) nat length l).

.. _auto_decl_implicit_args:

Automatic declaration of implicit arguments
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

   The ":n:`default implicits`" :token:`args_modifier` clause tells Rocq to automatically determine the
   implicit arguments of the object.

   Auto-detection is governed by flags specifying whether strict,
   contextual, or reversible-pattern implicit arguments must be
   considered or not (see :ref:`controlling-strict-implicit-args`, :ref:`controlling-contextual-implicit-args`,
   :ref:`controlling-rev-pattern-implicit-args` and also :ref:`controlling-insertion-implicit-args`).

.. example:: Default implicits

   .. rocqtop:: reset all

      Inductive list (A:Set) : Set :=
      | nil : list A
      | cons : A -> list A -> list A.

      Arguments cons : default implicits.

      Print Implicit cons.

      Arguments nil : default implicits.

      Print Implicit nil.

      Set Contextual Implicit.

      Arguments nil : default implicits.

      Print Implicit nil.

The computation of implicit arguments takes account of the unfolding
of :term:`constants <constant>`. For instance, the variable ``p`` below has type
``(Transitivity R)`` which is reducible to
``forall x,y:U, R x y -> forall z:U, R y z -> R x z``. As the variables ``x``, ``y`` and ``z``
appear strictly in the :term:`body` of the type, they are implicit.

.. rocqtop:: all

   Parameter X : Type.

   Definition Relation := X -> X -> Prop.

   Definition Transitivity (R:Relation) := forall x y:X, R x y -> forall z:X, R y z -> R x z.

   Parameters (R : Relation) (p : Transitivity R).

   Arguments p : default implicits.

   Print p.

   Print Implicit p.

   Parameters (a b c : X) (r1 : R a b) (r2 : R b c).

   Check (p r1 r2).


.. _renaming_implicit_arguments:

Renaming implicit arguments
~~~~~~~~~~~~~~~~~~~~~~~~~~~

.. example:: (continued)  Renaming implicit arguments

   .. rocqtop:: all

      Arguments p [s t] _ [u] _: rename.

      Check (p r1 (u:=c)).

      Check (p (s:=a) (t:=b) r1 (u:=c) r2).

      Fail Arguments p [s t] _ [w] _ : assert.

.. _binding_to_scope:

Binding arguments to scopes
~~~~~~~~~~~~~~~~~~~~~~~~~~~

   The following command declares that the first two arguments of :g:`plus_fct`
   are interpreted in the :token:`scope` delimited by the key ``F``
   and the third argument is first interpreted in the scope delimited by
   the key ``R``, then in ``F`` (when a notation has
   no interpretation in ``R``).

      .. rocqdoc::

         Arguments plus_fct (f1 f2)%_F x%_R%_F.

   When interpreting a term, if some of the arguments of :token:`reference` are built
   from a notation, then this notation is interpreted in the scope stack
   extended by the scopes bound (if any) to this argument. When using ``%_``, the effect of
   these scopes is limited to the argument itself. It does not propagate to
   subterms but the subterms that, after interpretation of the notation,
   turn to be themselves arguments of a reference are interpreted
   according to the argument scopes bound to this reference.
   When using ``%``, the scope propagates to subterms.

.. note::

   In notations, the subterms matching the identifiers of the
   notations are interpreted in the scope in which the identifiers
   occurred at the time of the declaration of the notation. Here is an
   example:

   .. rocqtop:: all

      Parameter g : bool -> bool.
      Declare Scope mybool_scope.

      Notation "@@" := true (only parsing) : bool_scope.
      Notation "@@" := false (only parsing): mybool_scope.

      Bind Scope bool_scope with bool.
      Notation "<< x >>" := (g x).
      Check << @@ >>.
      Arguments g _%_mybool_scope.
      Check << @@ >>.
      Delimit Scope mybool_scope with mybool.
      Check << @@%mybool >>.

.. _Args_effect_on_unfolding:

Effects of :cmd:`Arguments` on unfolding
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

+ `simpl never` indicates that a :term:`constant` should not be unfolded by :tacn:`cbn` or
  :tacn:`simpl` when in head position. Note that in the case of :tacn:`simpl`, the
  modifier does not apply to reduction of the main argument of a `match`, `fix`,
  primitive projection, or of an unfoldable constant hiding a `match`,
  `fix` or primitive projection.

  .. example::

     .. rocqtop:: all

        Arguments Nat.sub n m : simpl never.

  After that command an expression like :g:`(Nat.sub (S x) y)` is left
  untouched by the tactics :tacn:`cbn` and :tacn:`simpl`.

  Otherwise, an expression like :g:`(Nat.sub (S x) 0) + 1`
  reduces to :g:`S (x + 1)` for :tacn:`simpl` because `Nat.sub`
  is the main argument of `+` in this case.

+ A :term:`constant` can be marked to be unfolded only if it's applied to at least
  the arguments appearing before the `/` in a :cmd:`Arguments` command.

  .. example::

     .. rocqtop:: all

        Definition fcomp A B C f (g : A -> B) (x : A) : C := f (g x).
        Arguments fcomp {A B C} f g x /.
        Notation "f \o g" := (fcomp f g) (at level 50).

  After that command the expression :g:`(f \o g)` is left untouched by
  :tacn:`simpl` while :g:`((f \o g) t)` is reduced to :g:`(f (g t))`.
  The same mechanism can be used to make a :term:`constant` volatile, i.e.
  always unfolded.

  .. example::

     .. rocqtop:: all

        Definition volatile := fun x : nat => x.
        Arguments volatile / x.

+ A :term:`constant` can be marked to be unfolded only if an entire set of
  arguments evaluates to a constructor. The ``!`` symbol can be used to mark
  such arguments.

  .. example::

     .. rocqtop:: all

        Arguments minus !n !m.

  After that command, the expression :g:`(minus (S x) y)` is left untouched
  by :tacn:`simpl`, while :g:`(minus (S x) (S y))` is reduced to :g:`(minus x y)`.

+ `simpl nomatch` indicates that a :term:`constant` should not be unfolded if it would expose
  a `match` construct in the head position.  This affects the :tacn:`cbn`,
  :tacn:`simpl` and :tacn:`hnf` tactics.

  .. example::

     .. rocqtop:: all

        Arguments minus n m : simpl nomatch.

  In this case, :g:`(minus (S (S x)) (S y))` is simplified to :g:`(minus (S x) y)`
  even if an extra simplification is possible.

  In detail: the tactic :tacn:`simpl` first applies βι-reduction. Then, it
  expands transparent :term:`constants <constant>` and tries to reduce further using βι-reduction.
  But, when no ι rule is applied after unfolding then
  δ-reductions are not applied. For instance trying to use :tacn:`simpl` on
  :g:`(plus n O) = n` changes nothing.


.. _bidirectionality_hints:

Bidirectionality hints
~~~~~~~~~~~~~~~~~~~~~~

When type-checking an application, Rocq normally does not use information from
the context to infer the types of the arguments. It only checks after the fact
that the type inferred for the application is coherent with the expected type.
Bidirectionality hints make it possible to specify that after type-checking the
first arguments of an application, typing information should be propagated from
the context to help inferring the types of the remaining arguments.

.. todo the following text is a start on better wording but not quite complete.
   See https://github.com/rocq-prover/rocq/pull/11718#discussion_r410219992

  ..
  Two common methods to determine the type of a construct are:

  * *type checking*, which is verifying that a construct matches a known type, and
  * *type inference*, with is inferring the type of a construct by analyzing the construct.

  Methods that combine these approaches are known as *bidirectional typing*.
  Rocq normally uses only the first approach to infer the types of arguments,
  then later verifies that the inferred type is consistent with the expected type.
  *Bidirectionality hints* specify to use both methods: after type checking the
  first arguments of an application (appearing before the `&` in :cmd:`Arguments`),
  typing information from them is propagated to the remaining arguments to help infer their types.

An :cmd:`Arguments` command containing :n:`@arg_specs__1 & @arg_specs__2`
provides bidirectionality hints.
It tells the typechecking algorithm, when type checking
applications of :n:`@qualid`, to first type check the arguments in
:n:`@arg_specs__1` and then propagate information from the typing context to
type check the remaining arguments (in :n:`@arg_specs__2`).

.. example:: Bidirectionality hints, example with coercion

   In a context where a coercion was declared from ``bool`` to ``nat``
   (see section :ref:`coercions`):

   .. rocqtop:: in reset

      Definition b2n (b : bool) := if b then 1 else 0.
      Coercion b2n : bool >-> nat.

   Rocq cannot automatically coerce existential statements over ``bool`` to
   statements over ``nat``, because the need for inserting a coercion is known
   only from the expected type of a subterm:

   .. rocqtop:: all

      Fail Check (ex_intro _ true _ : exists n : nat, n > 0).

   However, a suitable bidirectionality hint makes the example work:

   .. rocqtop:: all

      Arguments ex_intro _ _ & _ _.
      Check (ex_intro _ true _ : exists n : nat, n > 0).

.. example:: Bidirectionality hints, example with number comparison

   Bidirectionality hints can be used without coercions,
   as shown by the following example.

   One could provide arguments with simpler types than expected
   (or even fully implicit), and let Rocq infer the correct one.
   For instance, consider the following definition:

   .. rocqtop:: in reset

      Import Nat.

      Definition leb_implies_le {n m} (H : (n <=? m) = true) : n <= m.
      Proof.
         revert m H; induction n as [| n IH]; intros m; [intros _; exact (le_0_n _) |].
         destruct m; intros [= H]; apply le_n_S, IH; exact H.
      Qed.

   One could use leb_implies_le to prove ``3 <= 4`` without providing
   an explicit proof of ``3 <=? 4 = true``, by using ``eq_refl`` in ``H``'s place.

   Rocq is able to infer that ``n = 3`` and ``m = 4`` by using ``3 <= 4`` from the
   expected type and ``n <= m`` from the definition of ``leb_implies_le``.
   But it cannot use these values to infer that H's type should be ``(3 <=? 4) = true``
   from ``(?n <=? ?m) = true`` as one could expect. The reason is that Rocq doesn't
   make types infered for some arguments available for the inference of the
   remaining arguments:

   .. rocqtop:: all

      Fail Check leb_implies_le (eq_refl _) : 3 <= 4.

   However, by using a bidirectionality hint, values infered for arguments on the left of ``&``
   are propagated to those on the right. This makes values ``n = 3`` and ``m = 4`` propagate to ``H``,
   allowing ``(?n <=? ?m)`` to be reduced to ``true``:

   .. rocqtop:: all

      Arguments leb_implies_le n m & H.
      Check leb_implies_le (eq_refl _) : 3 <= 4.

Rocq will attempt to produce a term which uses the arguments you
provided, but in some cases involving Program mode the arguments after
the bidirectionality starts may be replaced by convertible but
syntactically different terms.

.. _typeclass_triggers:

Typeclass triggers
~~~~~~~~~~~~~~~~~~

When type checking an application, Rocq normally postpones the resolution of
typeclass constraints (see :ref:`typeclasses`) until the whole term has been
type checked, or until the lack of an instance blocks type checking.

An :cmd:`Arguments` command containing :n:`@arg_specs__1 ? @arg_specs__2`
places a *typeclass trigger* between :n:`@arg_specs__1` and
:n:`@arg_specs__2`. When the type checking algorithm reaches the trigger,
that is, after type checking the arguments in :n:`@arg_specs__1`, it solves
the typeclass constraints occurring on the left of the trigger (in the
function and in the arguments in :n:`@arg_specs__1`). Only then does it
type check the arguments in :n:`@arg_specs__2`, which can therefore rely on
the instances that were found.

The trigger fires only if the application has at least as many arguments
as there are on the left of the `?`, including the implicit ones.
It cannot be put before the first argument.

A typeclass trigger can be combined with a bidirectionality hint
(see :ref:`bidirectionality_hints`), and their relative order matters:

- with :n:`@arg_specs__1 & ? @arg_specs__2` the type of the application is first
  unified with the type expected by the context, as with a simple `&`, and then
  typeclass constraints are solved. Resolution can hence use the information
  coming from the context;
- with :n:`@arg_specs__1 ? & @arg_specs__2` typeclass constraints are solved
  first, and only then the type of the application is unified with the type
  expected by the context.

More generally, a trigger placed anywhere on the right of the `&` fires after
the unification with the expected type. If there is no expected type, the `&`
has no effect and the trigger behaves as if it was alone.

If no instance can be found for a typeclass constraint on the left of the
trigger, the behavior depends on whether unresolved existential variables
are allowed in the term being type checked. If they are not, as with
:tacn:`exact`, an error is raised immediately. Otherwise, as with
:tacn:`refine` or :attr:`refine`, the constraint is left unsolved, and it
becomes a goal if it is still unsolved at the end.

.. example:: Typeclass triggers

   The type of the last argument of ``k`` is computed by the instance
   of ``Carrier``:

   .. rocqtop:: in reset

      Class Carrier (A : Type) := { carrier : Type; witness : carrier }.
      Instance carrier_bool : Carrier bool := { carrier := nat; witness := 0 }.
      Definition k (A : Type) {C : Carrier A} (x : carrier) : unit := tt.

   Without a trigger, the instance is not known yet when the last argument
   is type checked, so the tactic in that argument sees the goal
   ``carrier`` (an application of a projection to an existential variable)
   and does not know it is ``nat``:

   .. rocqtop:: all

      Fail Check k bool ltac:(constructor).

   A typeclass trigger after the instance makes it available to the
   tactic:

   .. rocqtop:: all

      Arguments k _ _ ? _.
      Check k bool ltac:(constructor).

.. example:: Typeclass triggers and bidirectionality hints

   .. rocqtop:: in reset

      Class Succ (m n : nat) := { pf : n = S m }.
      Hint Mode Succ ! - : typeclass_instances.
      Instance succ_S n : Succ n (S n) := {| pf := eq_refl |}.
      Definition phant (n : nat) := nat.
      Definition f (n : nat) {m : nat} {s : Succ n m} (k : nat) (e : k = m) : phant n := k.

   With `& ?`, ``n`` is known to be ``2`` thanks to the expected type when the
   constraint ``Succ n m`` is solved. Hence ``m`` is known to be ``3`` when the
   last argument is type checked:

   .. rocqtop:: all

      Arguments f _ {_ _} & ? _ _.
      Check f _ 3 eq_refl : phant 2.
      Fail Check f _ 10 eq_refl : phant 2.

   With `? &`, ``n`` is not known when the trigger fires: the mode of ``Succ``
   blocks resolution, which is postponed. The last argument is then accepted,
   setting ``m`` to ``10``, and the error is about the missing instance:

   .. rocqtop:: all

      Arguments f _ {_ _} ? & _ _.
      Fail Definition x : phant 2 := f _ 10 eq_refl.

.. example:: Typeclass triggers and unresolved constraints

   .. rocqtop:: in reset

      Class Carrier (A : Type) := { carrier : Type; witness : carrier }.
      Definition g (A : Type) {C : Carrier A} (x : A) (y : nat) : unit := tt.
      Arguments g _ _ ? _ _.

   There is no instance of ``Carrier nat``, and the trigger reports it
   before type checking the ill-typed argument ``true``:

   .. rocqtop:: all

      Goal unit.
      Proof.
      Fail exact (g nat 1 true).
      Abort.

   With :attr:`refine`, the missing instance becomes a goal:

   .. rocqtop:: all

      #[refine] Definition x := g nat 1 0.
      Proof.
        exact {| carrier := nat; witness := 0 |}.
      Defined.
