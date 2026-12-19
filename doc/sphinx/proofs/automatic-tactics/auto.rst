.. _automation:

=========================
Programmable proof search
=========================

Tactics
-------

.. tacn:: auto {? @nat_or_var } {? @auto_using } {? @hintbases }

   .. insertprodn auto_using hintbases

   .. prodn::
      auto_using ::= using {+, @one_term }
      hintbases ::= with *
      | with {+ @ident }

   Implements a Prolog-like resolution procedure to solve the
   current goal. It first tries to solve the goal using the :tacn:`assumption`
   tactic, then it reduces the goal to an atomic one using :tacn:`intros` and
   introduces the newly generated hypotheses as hints. Then it looks at
   the list of tactics associated with the head symbol of the goal and
   tries to apply one of them.  This process is recursively applied to the
   generated subgoals.

   .. comment "introduces the newly generated hyps as hints": done in
      Hints.make_local_hint_db, which also adds constructor hints. eauto
      also calls this, tc eauto uses different code

   Within each hintbase, lower cost tactics are tried before higher-cost
   tactics.  When multiple hintbases are specified, all hints in the
   first database are tried before any in the second database (and so forth)
   regardless of their cost (unlike :tacn:`eauto` and :tacn:`typeclasses eauto`).

   :n:`@nat_or_var`
     Specifies the maximum search depth.  The default is 5.

   :n:`using {+, @one_term }`

      Uses lemmas :n:`{+, @one_term }` in addition to hints. If :n:`@one_term` is an
      inductive type, the collection of its constructors are added as hints.

      Note that hints passed through the `using` clause are used in the same
      way as if they were passed through a hint database. Consequently,
      they use a weaker version of :tacn:`apply` and :n:`auto using @one_term`
      may fail where :n:`apply @one_term` succeeds.

      .. todo
         Given that this can be seen as counter-intuitive, it could be useful
         to have an option to use full-blown :tacn:`apply` for lemmas passed
         through the `using` clause. Contributions welcome!

   :n:`with *`
     Use all existing hint databases. Using this variant is highly discouraged
     in finished scripts since it is both slower and less robust than explicitly
     selecting the required databases.

   :n:`with {+ @ident }`
     Use the hint databases :n:`{+ @ident}` in addition to the database ``core``.
     Use the fake database `nocore` to omit `core`.

   If no `with` clause is given, :tacn:`auto` only uses the hypotheses of the
   current goal and the hints of the database named ``core``.

   :tacn:`auto` generally either completely solves the goal or
   leaves it unchanged.  Use :tacn:`solve` `[ auto ]` if you want a failure
   when they don't solve the goal.  :tacn:`auto` will fail if :tacn:`fail`
   or :tacn:`gfail` are invoked directly or indirectly, in which case setting
   the :flag:`Ltac Debug` may help you debug the failure.

   .. warning::

      :tacn:`auto` uses a weaker version of :tacn:`apply` that is closer to
      :tacn:`simple apply` so it is expected that sometimes :tacn:`auto` will
      fail even if applying manually one of the hints would succeed.

   .. seealso::
      :ref:`hintdatabases` for the list of
      pre-defined databases and the way to create or extend a database.

   .. tacn:: info_auto {? @nat_or_var } {? @auto_using } {? @hintbases }

      Behaves like :tacn:`auto` but shows the tactics it uses to solve the goal. This
      variant is very useful for getting a better understanding of automation, or
      to know what lemmas/assumptions were used.

   .. warn:: Use of the non-reference term @term in “using” clauses is ignored
      :name: non-reference-hint-using

      Any non-reference term passed in a `using` clause is ignored. We
      recommend adding such hints to the context via the :tacn:`pose proof`
      tactic instead. For backwards compatibility, we still parse any term
      in `using` clause for the time being, but you should consider
      removing them.

.. _info_auto_not_exact:

      The tactics shown in the info or debug output currently don't
      correspond exactly to the variants that proof search tactics such
      as :tacn:`auto` use, but they are close.

      Occasionally the tactics shown (after removing tactics that were
      backtracked) may not always work as a replacement for the proof search
      tactic.  For example:

      .. example:: `info_auto` output that isn't a valid proof

         The output isn't accepted as a proof because the conversion
         constraints are solved by default after every statement but
         are not solved internally by :tacn:`auto` as it searches for
         a proof.

         .. rocqtop:: in

            Create HintDb db.

            Hint Resolve conj : db.
            Hint Resolve eq_refl : db.

            Goal forall n, n=1 -> exists x y : nat, x = y /\ x = 0.
            Proof.
            intros.
            do 2 eexists; subst.      (* Fix 2: replace with "do 2 (eexists; subst)." *)

         .. rocqtop:: all

            Succeed info_auto with nocore db.
            simple apply conj.           (* from info_auto output *)
              Fail simple apply @eq_refl.  (* Fix 1: change to "2: simple apply @eq_refl" *)
              (* simple apply @eq_refl. *)

         .. rocqtop:: none abort

         One fix is to apply the tactics to the goals in a non-default
         order.  Another would be to add parentheses to the `do 2`,
         which gives a different result.  The fixes are shown inline
         in the example.

   .. tacn:: debug auto {? @nat_or_var } {? @auto_using } {? @hintbases }

      Behaves like :tacn:`auto` but shows the tactics it tries to solve the goal,
      including failing paths.

.. tacn:: trivial {? @auto_using } {? @hintbases }
          debug trivial {? @auto_using } {? @hintbases }
          info_trivial {? @auto_using } {? @hintbases }

   Like :tacn:`auto`, but is not recursive
   and only tries hints with zero cost. Typically used to solve goals
   for which a lemma is already available in the specified :n:`hintbases`.

.. flag:: Info Auto
          Debug Auto
          Info Trivial
          Debug Trivial

   These :term:`flags <flag>` enable printing of informative or debug information for
   the :tacn:`auto` and :tacn:`trivial` tactics.

.. tacn:: eauto {? @nat_or_var } {? @auto_using } {? @hintbases }

   Generalizes :tacn:`auto`. While :tacn:`auto` does not try
   resolution hints which would leave existential variables in the goal,
   :tacn:`eauto` will try them.  Also, :tacn:`eauto` internally uses :tacn:`eassumption`
   instead of :tacn:`assumption` and, when needed, a tactic similar to :tacn:`simple eapply`
   instead of a tactic similar to :tacn:`simple apply`.
   As a consequence, :tacn:`eauto` can solve goals such as:

   .. example::

      .. rocqtop:: all

         Hint Resolve ex_intro : core.
         Goal forall P:nat -> Prop, P 0 -> exists n, P n.
         Proof.
         eauto.

      `ex_intro` is declared as a hint so the proof succeeds.

   .. seealso:: :ref:`hintdatabases`

   .. tacn:: info_eauto {? @nat_or_var } {? @auto_using } {? @hintbases }

      The various options for :tacn:`info_eauto` are the same as for :tacn:`info_auto`.
      Note that the tactics shown (after removing tactics that were
      backtracked) may not always work as a replacement for the proof search
      tactic.  See :ref:`here <info_auto_not_exact>`.

   :tacn:`eauto` uses the following flags:

   .. flag:: Info Eauto
             Debug Eauto
      :undocumented:

   .. tacn:: debug eauto {? @nat_or_var } {? @auto_using } {? @hintbases }

      Behaves like :tacn:`eauto` but shows the tactics it tries to solve the goal,
      including failing paths.

.. tacn:: autounfold {? @hintbases } {? @simple_occurrences }

   Unfolds constants that were declared through a :cmd:`Hint Unfold`
   in the given databases.

   :n:`@simple_occurrences`
     Performs the unfolding in the specified occurrences.

.. tacn:: autounfold_one {? @hintbases } {? in @ident }
   :undocumented:

.. tacn:: autorewrite {? {| -> | <- } } {? * } with {+ @ident } {? @occurrences } {? using @ltac_expr }

   `*`
     If present, rewrite all occurrences whose side conditions are solved.

   :n:`{| -> | <- }`
     The second form temporarily reverses the direction all equalities
     registered in the rewriting rule base :n:`@ident`.

   :n:`with {+ @ident }`
     Specifies the rewriting rule bases to use.

   :n:`@occurrences`
     Performs rewriting in the specified occurrences.  Note: the `at` clause
     is currently not supported.

     .. exn:: The "at" syntax isn't available yet for the autorewrite tactic.

        Appears when there is an `at` clause on the conclusion.

   :n:`using @ltac_expr`
     :token:`ltac_expr` is applied to the main subgoal after each rewriting step.

   Applies rewritings according to the rewriting rule bases :n:`{+ @ident }`.

   For each rule base, applies each rewriting to the main subgoal until
   it fails. Once all the rules have been processed, if the main subgoal has
   changed then the rules
   of this base are processed again. If the main subgoal has not changed then
   the next base is processed. For the bases, the behavior is very similar to
   the processing of the rewriting rules.

   The rewriting rule bases are built with the :cmd:`Hint Rewrite`
   command.

.. warning::

   This tactic may loop if you build non-terminating rewriting systems.

.. seealso::

   :cmd:`Hint Rewrite` for feeding the database of lemmas used by
   :tacn:`autorewrite` and :tacn:`autorewrite` for examples showing the use of this tactic.
   Also see :ref:`strategies4rewriting`.

Here are two examples of ``autorewrite`` use. The first one ( *Ackermann
function*) shows actually a quite basic use where there is no
conditional rewriting. The second one ( *Mac Carthy function*)
involves conditional rewritings and shows how to deal with them using
the optional tactic of the ``Hint Rewrite`` command.

.. example:: Ackermann function

   .. rocqtop:: in reset

      Parameter Ack : nat -> nat -> nat.

   .. rocqtop:: in

      Axiom Ack0 : forall m:nat, Ack 0 m = S m.
      Axiom Ack1 : forall n:nat, Ack (S n) 0 = Ack n 1.
      Axiom Ack2 : forall n m:nat, Ack (S n) (S m) = Ack n (Ack (S n) m).

   .. rocqtop:: in

      Create Rewrite HintDb base0.
      Global Hint Rewrite Ack0 Ack1 Ack2 : base0.

   .. rocqtop:: all

      Lemma ResAck0 : Ack 3 2 = 29.
      Proof.
      autorewrite with base0 using try reflexivity.

.. example:: MacCarthy function

   This example requires the Stdlib library.

   .. rocqtop:: in reset extra-stdlib

      From Stdlib Require Import Arith Lia.

   .. rocqtop:: in extra-stdlib

      Parameter g : nat -> nat -> nat.

   .. rocqtop:: in extra-stdlib

      Axiom g0 : forall m:nat, g 0 m = m.
      Axiom g1 : forall n m:nat, (n > 0) -> (m > 100) -> g n m = g (pred n) (m - 10).
      Axiom g2 : forall n m:nat, (n > 0) -> (m <= 100) -> g n m = g (S n) (m + 11).

   .. rocqtop:: in extra-stdlib

      Create Rewrite HintDb base1.
      Global Hint Rewrite g0 g1 g2 using lia : base1.

   .. rocqtop:: in extra-stdlib

      Lemma Resg0 : g 1 110 = 100.
      Proof.

   .. rocqtop:: out extra-stdlib

      Show.

   .. rocqtop:: all extra-stdlib

      autorewrite with base1 using reflexivity || simpl.

   .. rocqtop:: none extra-stdlib

      Qed.

   .. rocqtop:: all extra-stdlib

      Lemma Resg1 : g 1 95 = 91.
      Proof.

   .. rocqtop:: all extra-stdlib

      autorewrite with base1 using reflexivity || simpl.

   .. rocqtop:: none extra-stdlib

      Qed.

.. tacn:: easy

   This tactic tries to solve the current goal by a number of standard closing steps.
   In particular, it tries to close the current goal using the closing tactics
   :tacn:`trivial`, :tacn:`reflexivity`, :tacn:`symmetry`, :tacn:`contradiction`
   and :tacn:`inversion` of hypothesis.
   If this fails, it tries introducing variables and splitting and-hypotheses,
   using the closing tactics afterwards, and splitting the goal using
   :tacn:`split` and recursing.

   This tactic solves goals that belong to many common classes; in particular, many cases of
   unsatisfiable hypotheses, and simple equality goals are usually solved by this tactic.

.. tacn:: now @ltac_expr

   Run :n:`@tactic` followed by :tacn:`easy`. This is a notation for :n:`@tactic; easy`.

.. _hintdatabases:

Hint databases
--------------

Hints used by :tacn:`auto`, :tacn:`eauto` and other tactics are stored in hint
databases.  Each database maps head symbols to a list of hints.  Use the
:cmd:`Print Hint` command to view a database.

Each hint has a cost and an optional pattern. Hints with lower
cost are tried first.  (Cost is not used to limit the scope of searches.)
:tacn:`auto` tries a hint when the conclusion of the current goal matches its
pattern or when the hint has no pattern.

Creating hint databases
```````````````````````

Use :cmd:`Create HintDb` command to create hint databases.  The new databases
have the default setting `Transparent` for `Constants`, `Projections` and `Variables`.
We recommend using :cmd:`Hint Constants`, :cmd:`Hint Projections` and
:cmd:`Hint Variables` immediately after :cmd:`Create HintDb` to make these settings explicit.

Alternatively, adding a hint to an unknown database creates the latter
implicitly, but this behavior is deprecated as of Rocq 9.2.  Implicitly
created databases have the `Opaque` setting for `Constants`, `Projections`
and `Variables`.

The proof search tactics use unification to choose which tactics to try, for example
whether the goal unifies with a theorem given by :cmd:`Hint Resolve`.

Use :cmd:`Hint Opaque` and :cmd:`Hint Transparent` to control the opacity of
individual items during this initial unification.  These settings are distinct from the
non-hint :cmd:`Opaque` and :cmd:`Transparent` settings.  Hint opacity settings
influence which hints the search tactics try, but in some cases they also affect how
selected tactics are executed.  (In particular, :tacn:`typeclasses eauto` uses the equivalent of
:tacn:`autoapply` when applying :cmd:`Hint Resolve` hints, which explicitly use the hint
opacity settings.  :tacn:`auto` and :tacn:`eauto` don't do this.)

.. cmd:: Create HintDb @ident {? discriminated }

   If there is no hint database named :n:`@ident`, creates a new hint database
   with that name.  Otherwise, does nothing.

   All constants, variables and projections are set to default to unfoldable (use
   :cmd:`Hint Constants`, :cmd:`Hint Projections` and :cmd:`Hint Variables`
   to change this).  For better performance, we recommend setting each of these
   to :n:`Opaque` and then using :cmd:`Hint Transparent` for specific items
   when necessary.

   By default, hint databases are undiscriminated.  We recommend using `discriminated`
   because it generally performs better.

   This command accepts attributes :attr:`local`, :attr:`export` and :attr:`global`.
   The default is :attr:`local` in sections and :attr:`global` outside sections.


.. _hint_performance_considerations:

Deciding which hints to try
```````````````````````````

The proof search tactics decide which hints to try by first selecting hints
whose pattern has the same :term:`head constant` as the goal.  Then the selected
hints are tried as follows:

- For hints other than :cmd:`Hint Extern`: If the database is discriminated, only
  matching hints are tried.  Hints match if all compared items that are opaque in
  both the goal and the pattern are identical.  Marking definitions as Hint Opaque
  reduces the number of matches, but it may cause some proof searches that previously
  worked to fail.

  Otherwise (if not discriminated), all hints will be tried.  (Therefore, use
  `discriminated` databases whenever possible.)
- For `Extern` hints: If the hint has a pattern, hints matching the goal will be tried.
  In this case, matching uses a form of `syntactic unification
  <https://en.wikipedia.org/wiki/Unification_(computer_science)#Examples_of_syntactic_unification_of_first-order_terms>`_),
  treating everything as hint opaque.

  Otherwise (if there is no pattern), all hints will be tried. (Therefore, provide a
  pattern in `Extern` hints whenever possible.)

.. todo Mention that apply will use conversion (after bug is fixed)

  .. comment:
     discriminated matches patterns: see test-suite/output/disc_uses_patterns.v
     discriminated with transparent: see test-suite/output/disc_with_transparent.v
     non-discriminated ignores patterns: see test-suite/output/nondisc_ignores_pattern.v
     Extern uses syntactic unification: see test-suite/success/hint_extern_syntactic_unify.v
     Extern with no pattern:  see test-suite/output/extern_no_pattern.v

  .. comment not sure: Note: currently, proof search tactics won't unfold the head constant even if it is transparent.

.. warn:: @ident already exists and is {? not } discriminated
   :name: mismatched-hint-db

   `Create HintDb` will not change whether a pre-existing database is
   discriminated.

.. cmd:: Create Rewrite HintDb @ident

   Like :cmd:`Create HintDb`, but creates a database for :cmd:`Hint Rewrite` declarations
   instead.

   .. warn:: Rewrite hint database @ident already exists.
      :name: already-declared-rewrite-hint-db
      :undocumented:

Hint databases defined in the Rocq standard library
```````````````````````````````````````````````````

Several hint databases are defined in the Rocq standard library. The
database contains the hints declared for it in the currently loaded modules
(subject to :ref:`locality attributes<controlling-locality-of-commands>`) as
well as any added in the current module.
Requiring additional modules (:cmd:`Require`) may add more hints.

At Rocq startup, only the core database is nonempty and ready to be used immediately.

:core: This special database is automatically used by ``auto``, except when
       pseudo-database ``nocore`` is given to ``auto``. The core database
       contains only basic lemmas about negation, conjunction, and so on.
       Most of the hints in this database come from the Init and Logic directories.

:arith: all lemmas about Peano’s arithmetic proved in the
        directories Init and Arith.

:zarith: lemmas about binary signed integers from the
         directories theories/ZArith. The database also contains
         high-cost hints that call :tacn:`lia` on equations and
         inequalities in ``nat`` or ``Z``.

:bool: lemmas about booleans, mostly from directory theories/Bool.

:datatypes: lemmas about lists, streams and so on that are mainly proved
            in the Lists subdirectory.

:sets: lemmas about sets and relations from the directories Sets and
       Relations.

:typeclass_instances: special database containing all typeclass instances declared in the
                      environment, including those used for ``setoid_rewrite``,
                      from the Classes directory.

:fset: internal database for the implementation of the ``FSets`` library.

:ordered_type: lemmas about ordered types (as defined in the legacy ``OrderedType`` module),
               mainly used in the ``FSets`` and ``FMaps`` libraries.

You are advised not to put your own hints in the core database, but
instead to use one or more databases specific to your development.

.. _creating_hints:

Creating Hints
--------------

   The various `Hint` commands share these elements:

   :n:`{? : {+ @ident } }` specifies the hint database(s) to add to.

   .. warn:: Adding and removing hints in the core database implicitly is deprecated.
      :name: implicit-core-hint-db

      .. deprecated:: 8.10

      If no :token:`ident`\s are given, the hint is added to the `core` database.

   .. warn:: Implicitly declaring hint databases is deprecated.
      :name: implicit-create-hint-db

      If a :n:`@ident` is not a known hint database, it is automatically created.

      .. deprecated:: 9.2

      Use :cmd:`Create HintDb` before adding hints to a database.


   Hints in hint databases are ordered, which is the order in which they're
   tried, as shown by the :cmd:`Print HintDb` command.
   Hints with lower costs are tried first.  Hints with the same cost are tried
   in reverse of their order of definition, i.e., last to first.

   Rewrites with theorems such as :n:`forall n m, n+m=m+n` or
   :n:`forall n m p, (n+m)+p=n+(m+p)` (eg :n:`Hint Extern ... => rewrite ...`)
   should be used only in :cmd:`Hint Immediate` to prevent them from wastefully
   being applied .

   Outside of sections, these commands support the :attr:`local`, :attr:`export`
   and :attr:`global` attributes. :attr:`export` is the default.

   Inside sections, :cmd:`Hint Immediate`, :cmd:`Hint Unfold`,
   :cmd:`Hint Extern`, and :cmd:`Hint Rewrite` only support the :attr:`local`
   attribute.  :cmd:`Hint Resolve` and :cmd:`Hint Constructors` also support
   :attr:`export` and :attr:`global`, subject to the section-discharge
   restrictions described below.  :attr:`local` is the default for all hint
   commands inside sections.

   + :attr:`local` hints are never visible from other modules, even if they
     :cmd:`Import` or :cmd:`Require` the current module.

   + :attr:`export` hints are visible from other modules when they :cmd:`Import` the current
     module, but not when they only :cmd:`Require` it.

   + :attr:`global` hints are visible from other modules when they
     :cmd:`Require` the current module (submodules of the current module
     are considered :cmd:`Require`\d after their :cmd:`End`).

   .. versionchanged:: 8.18

      The default value for hint locality outside sections is
      now :attr:`export`. It used to be :attr:`global`.

   .. deprecated:: 9.2

      Implicitly creating a unknown database is now deprecated and will become
      an error.

   The `Hint` commands are:

   .. cmd:: Hint Resolve {+ {| @qualid | @one_term } } {? @hint_info } {? : {+ @ident } }
            Hint Resolve {| -> | <- } {+ @qualid } {? @natural } {? : {+ @ident } }
      :name: Hint Resolve; _

      .. insertprodn hint_info one_pattern

      .. prodn::
         hint_info ::= %| {? @natural } {? @one_pattern }
         one_pattern ::= @one_term

      The first form adds each :n:`@qualid` as a hint with the head symbol of the
      type of :n:`@qualid` to the specified hint databases (:n:`@ident`\s). If specified,
      :n:`@natural` is the cost of the hint; otherwise the cost of the hint is the number of
      subgoals generated by :tacn:`simple apply`. The
      associated pattern is inferred from the conclusion of the type of
      :n:`@qualid` or, if specified, the given :n:`@one_pattern`.

      If the inferred type
      of :n:`@qualid` does not start with a product, the command adds :tacn:`exact`
      :n:`@qualid` to the hint list.  If the type reduces to a type starting with a product,
      the command also adds :tacn:`simple apply` :n:`@qualid` to the hints list.
      Note that tactics printed in debug output are similar to but not exactly the same as the
      ones executed by proof search.
      Unlike :tacn:`auto` and :tacn:`eauto`,
      :tacn:`typeclasses eauto` uses a tactic equivalent to :tacn:`autoapply`,
      which behaves somewhat differently from :tacn:`simple apply`.
      Nonetheless, that tactic's debug output and the hint database misleadingly show
      :tacn:`simple apply`.

      If the inferred type of :n:`@qualid` contains a dependent
      quantification on a variable which occurs only in the premises of the type
      and not in its conclusion, no instance could be inferred for the variable by
      unification with the goal. In this case, the hint is only used by
      :tacn:`eauto` / :tacn:`typeclasses eauto`, but not by :tacn:`auto`.  A
      typical hint that would only be used by :tacn:`eauto` is a transitivity
      lemma.

      Within a section, :cmd:`Hint Resolve` supports :attr:`export` and
      :attr:`global` when no explicit :n:`@one_pattern` is supplied and the
      discharged hint can still be indexed by a global head symbol.  A section
      variable cannot itself be made a non-local hint.  These restrictions are
      checked by the hint command, before the section is closed.

      On section closure, Rocq rebuilds the hint from the generalized type of
      the referenced declaration.  If :n:`@natural` was omitted, the cost is
      recomputed from that generalized type; an explicitly supplied cost is
      preserved.  Generalization can also make previously inferable parameters
      unresolvable by :tacn:`auto`.  In that case the rebuilt hint is restricted
      to :tacn:`eauto`, and Rocq reports the transition.

      The locality then behaves as it does for hints declared directly in the
      containing module: an :attr:`export` hint is activated when that module is
      imported, whereas a :attr:`global` hint is activated whenever the module
      is loaded.  For example:

      .. rocqtop:: all reset

         Create HintDb section_hints.
         Inductive section_inhabited (A : Type) : Prop :=
         | section_inhabits : A -> section_inhabited A.
         Module ExportedHint.
           Section S.
             Context (A : Type) (a : A).
             Lemma inhabited_hint : section_inhabited A.
             Proof. exact (section_inhabits A a). Qed.
             #[export] Hint Resolve inhabited_hint : section_hints.
           End S.
         End ExportedHint.
         Import ExportedHint.
         Goal forall (A : Type) (a : A), section_inhabited A.
         Proof. intros; auto with section_hints. Qed.

      :cmd:`Hint Constructors` uses the same persistence and discharge rules,
      because it registers each constructor as a resolve hint.

      :n:`{| -> | <- }`
        The second form adds the left-to-right (`->`) or right-ot-left implication (`<-`)
        of a logical equivalence (`<->`) as a hint.  If needed, it defines a projection
        for the specified direction, which the hint applies with a restricted version of
        :tacn:`apply`.
        (For example, `Hint Resolve -> and_comm` defines `and_comm_proj_l2r`.)

      :n:`@one_term`
        Permits declaring a hint without declaring a new
        constant first. This is deprecated.

         .. exn:: Declaring arbitrary terms as hints is forbidden. You must declare a toplevel constant instead.
            :undocumented:

      :n:`@one_pattern`
        Overrides the default pattern, which may occasionally be useful.  For
        example, if a hint has the default pattern `_ = _`, you could limit
        the hint being tried only for `bool`\s with the pattern
        `(@eq bool _ _)`.

      .. exn:: @qualid cannot be used as a hint

         The head symbol of the type of :n:`@qualid` is a bound variable
         such that this tactic cannot be associated with a constant.

   .. cmd:: Hint Immediate {+ {| @qualid | @one_term } } {? : {+ @ident } }

      For each specified :n:`@qualid`, adds the tactic :tacn:`simple apply` :n:`@qualid;`
      :tacn:`solve` :n:`[` :tacn:`trivial` :n:`]` to the hint list
      associated with the head symbol of the type of :n:`@qualid`. The
      tactic fails if any of the subgoals generated by :tacn:`simple apply` :n:`@qualid` are
      not solved immediately by :tacn:`trivial` (which only tries tactics
      with cost 0).  This hint is useful to allow controlled use of theorems such as
      :n:`n+m=m+n` or :n:`(n+m)+p=n+(m+p)` that otherwise could be applied repeatedly
      without limit.
      The cost of this hint (which never generates subgoals) is always 1, so it won't be used
      by :tacn:`trivial` itself.

   .. comment I don't see why :n:`n+1=m+1 -> n=m` would be problematic

   .. cmd:: Hint Constructors {+ @qualid } {? : {+ @ident } }

      For each :n:`@qualid` that is an inductive type, adds all its constructors as
      hints of type ``Resolve``. Then, when the conclusion of current goal has the form
      :n:`(@qualid ...)`, :tacn:`auto` will try to apply each constructor using
      :tacn:`exact`.

      .. exn:: @qualid is not an inductive type
         :undocumented:

   .. cmd:: Hint Unfold {+ @qualid } {? : {+ @ident } }

      For each :n:`@qualid`, adds the tactic :tacn:`unfold` :n:`@qualid` to the
      hint list that will only be used when the :term:`head constant` of the goal is :token:`qualid`.
      Its cost is 4.

   .. cmd:: Hint {| Transparent | Opaque } {+ @qualid } {? : {+ @ident } }
      :name: Hint Transparent; Hint Opaque

      Adds transparency hints to the database, making each :n:`@qualid`
      transparent or opaque during resolution.  The proof search tactics use
      unification to determine whether to try most hints, for example checking if
      the goal unifies with the theorem used in a :cmd:`Hint Resolve` hint.
      Currently the head constant is always treated as opaque
      (see :ref:`example <head_const_opaque>`).  See
      :ref:`here <hint_performance_considerations>` for a description of how
      opaque and transparent affect which hints are tried.
      Note that transparency hints are independent of the non-hint :cmd:`Opaque`
      and :cmd:`Transparent` settings.

      .. example:: Transparency with Multiple Hint Databases

         To use different transparency settings for particular hints, put them
         in separate hint databases with distinct transparency settings and use
         :tacn:`typeclasses eauto`.  (This doesn't work for :tacn:`auto` or :tacn:`eauto`.):

         .. rocqtop:: in reset

            Definition one := 1.
            Theorem thm : one = 1.
            Proof. reflexivity. Qed.

            Create HintDb db1.
            Hint Opaque one : db1.
            Hint Resolve thm | 1 : db1.
            Create HintDb db2.

            Goal 1 = 1.
            Proof.
            (* "one" is not unfolded because it's opaque in db1, where bar is *)
            Fail typeclasses eauto with db1 db2 nocore.  (* fails with tc eauto *)
            Succeed eauto with db1 db2 nocore.           (* ignores the distinction *)
            Succeed auto with db1 db2 nocore.            (* ignores the distinction *)

            Hint Resolve thm | 2 : db2.
            (* "one" is unfolded because it's transparent (by default) in db2 *)
            Succeed typeclasses eauto with db1 db2 nocore.

         .. rocqtop:: none

            Abort.

      .. example:: Independence of Hint Opaque and Opaque

         .. rocqtop:: reset in

            Definition one := 1.
            Opaque one.  (* not relevant to hint selection *)

            Theorem bar: 1=1. Proof. reflexivity. Qed.

            Create HintDb db.       (* constants, etc. transparent by default *)
            Hint Opaque one : db.   (* except for "one" *)
            Hint Resolve bar : db.  (* hint is not tried if one is Hint Opaque *)
            Set Typeclasses Debug Verbosity 1.

            Goal one = 1.
            Proof.
            Fail typeclasses eauto with db nocore.  (* fail: no match for (one = 1) *)

            Hint Transparent one : db.
            Succeed typeclasses eauto with db nocore.  (* success: now bar is tried *)
            Fail unfold one.                           (* fail: one is still Opaque *)

         .. rocqtop:: none

            Abort.

.. _head_const_opaque:

      .. example:: Head Constants are always opaque

         Adding :n:`Hint Unfold Tru : db` will make `auto` succeed.  (If the goal
         was :n:`True = Tru`, the head constant is :n:`eq` and :n:`Tru` will be unfolded.)

         .. rocqtop:: reset in

            Definition Tru := True.

            Create HintDb db.
            Hint Constants Transparent : db.
            Hint Resolve I : db.
            Print HintDb db. (*  For XXX -> indicates XXX is the head constant *)
            Goal Tru.
            Proof.

         .. rocqtop:: all

              Fail progress auto with db.
              Hint Unfold Tru : db. (* workaround *)
              progress info_auto with db. (* works now! *)

         .. rocqtop:: none

            Abort.


      .. exn:: Cannot coerce @qualid to an evaluable reference.
         :undocumented:

   .. cmd:: Hint {| Constants | Projections | Variables } {| Transparent | Opaque } {? : {+ @ident } }
      :name: Hint Constants; Hint Projections; Hint Variables

      Sets the default transparency for constants (from :cmd:`Definition`\s and :cmd:`Example`\s),
      projections (from :cmd:`Record`\s and :cmd:`Structure`\s)
      or variables (from :cmd:`Hypotheses` and :cmd:`Variables`) for
      the specified hint databases.  Existing transparency settings for individual
      items (e.g., set with :cmd:`Hint Opaque`) are dropped.  Making items opaque
      can make proof search commands run faster (fewer unfoldings) but it can also
      prevent matching some hints.  We recommend setting each of these
      to :n:`Opaque` and then using :cmd:`Hint Transparent` for specific items as needed.
      We advise using this command just after a :cmd:`Create HintDb` command.

   .. cmd:: Hint Extern @natural {? @one_pattern } => @generic_tactic {? : {+ @ident } }

      Extends :tacn:`auto` with tactics other than :tacn:`apply` and
      :tacn:`unfold`. :n:`@natural` is the cost, :n:`@one_pattern` is the pattern
      to match and :n:`@ltac_expr` is the action to apply.

      We recommend providing a pattern whenever possible.  Hints with patterns
      are tried only if the pattern matches without unfolding transparent constants
      (i.e., a syntactic match).  Hints without patterns are always tried.

      **Usage tip**: tactics that can succeed even if they don't change the context,
      such as most of the :ref:`conversion tactics <applyingconversionrules>`, should
      be prefaced with :tacn:`progress` to avoid needless repetition of the tactic.

      **Usage tip**: Use a :cmd:`Hint Extern` with no pattern to do
      pattern matching on hypotheses using ``match goal with``
      inside the tactic.

      .. example::

         .. rocqtop:: in

            Hint Extern 4 (~(_ = _)) => discriminate : core.

         Now, when the head of the goal is an inequality, ``auto`` will try
         `discriminate` if it does not manage to solve the goal with hints with a
         cost less than 4.

      One can even use some sub-patterns of the pattern in
      the tactic script. A sub-pattern is a question mark followed by an
      identifier, like ``?X1`` or ``?X2``. Here is an example:

      .. example::

         .. rocqtop:: reset all

            Require Import ListDef.
            Create HintDb eqdec.
            Hint Extern 5 ({?X1 = ?X2} + {?X1 <> ?X2}) =>
              generalize  X1, X2; decide equality : eqdec.
            Goal forall a b:list (nat * nat), {a = b} + {a <> b}.
            Proof.
            info_auto with eqdec.

   .. cmd:: Hint Cut [ @hints_regexp ] {? : {+ @ident } }

      .. DISABLED insertprodn hints_regexp hints_regexp

      .. prodn::
         hints_regexp ::= {+ @qualid }   (hint or instance identifier)
         | _   (any hint)
         | @hints_regexp | @hints_regexp   (disjunction)
         | @hints_regexp @hints_regexp   (sequence)
         | @hints_regexp *   (Kleene star)
         | emp   (empty)
         | eps   (epsilon)
         | ( @hints_regexp )

      Adds another clause to the cut regular expression in the specfied hint
      databases.
      :n:`Hint Cut @hints_regexp` sets the cut expression
      to :n:`c | @hints_regexp`.  The initial cut expression is `emp`.

      Typeclass proof search and the :tacn:`typeclasses eauto` tactic
      (but not :tacn:`auto` or :tacn:`eauto`) use the cut expression to
      conditionally prevent using some hints based on the path of hints that
      have been successfully applied.
      The path is an ordered list of hint identifiers.  When the path plus
      the identifier of a candidate hint matches the cut expression, the hint
      is *not* applied.  (It is nothing like a cut in Prolog.)

      The hint identifier is the :n:`@qualid` that appears in the various
      `Hint` commands (e.g. as in :cmd:`Hint Resolve` `plus_O_n.`), with
      the following exceptions:

      - :cmd:`Hint Extern`\s do not have associated identifiers

      - For :cmd:`Hint Constructors`, which creates multiple hints, the identifiers
        are the names of the constructors.

      - For :cmd:`Hint Resolve` :n:`{| -> | <- } theorem`, the name is `theorem_proj_l2r`
        or `theorem_proj_r2l` depending on the direction of the arrow.

      The output of :cmd:`Print HintDb` shows the cut expression.

      .. warning::

         The regexp matches the entire path. Most hints will start with a
         leading `( _* )` to match the tail of the path. (Note that `(_*)`
         misparses since `*)` would end a comment.)

      .. warning::

         There is no operator precedence during parsing, one can
         check with :cmd:`Print HintDb` to verify the current cut expression.

   .. cmd:: Hint Mode @qualid {+ {| + | = | ! | - } } {? : {+ @ident } }

      Sets an optional mode of resolution for the identifier :n:`@qualid`. When
      proof search has a goal that ends in an application of :n:`@qualid` to
      arguments :n:`@arg ... @arg`, the mode tells if the hints associated with
      :n:`@qualid` can be applied or not, depending on a criterion on the arguments.
      A mode specification is a list of ``+``, ``=``, ``!`` or ``-`` items that specify if
      an argument of the identifier is to be treated as an input (``+``), if its
      head only is an input (``!``) or an output (``-``) of the identifier.
      Mode ``-`` matches any term, mode ``+`` matches a
      term if and only if it does not contain existential variables, while mode ``!``
      matches a term if and only if the *head* of the term is not an existential variable.
      The head of a term is understood here as the applicative head, recursively,
      ignoring casts. For a mode declaration to match a list of arguments, each argument should
      match its corresponding mode.

      Mode ``=`` poses no restrictions on the *presence* of evars in the term.
      Instead, it prevents hints from instantiating *any* existential variable
      occurring in an argument annotated with ``=`` during the application of
      the hint.

      Specifically, for :cmd:`Hint Resolve`, :cmd:`Hint Constructors`, and
      :cmd:`Hint Immediate`, this restriction applies only to the unification
      of the hint's conclusion with the current goal. Any subsequent resolution
      of subgoals generated by the hint is not restricted by any ``=`` mode of
      :n:`@qualid` (unless the subgoals are themselves applications of
      :n:`@qualid`).

      For ``=`` modes in :cmd:`Hint Extern`, typeclass resolution introduces a
      check after the hint's tactic code which rejects any solution the hint
      generates that results in the instantiation of any argument of
      :n:`@qualid` with a ``=`` mode. This check is performed before typeclass
      resolution continues with the subgoals resulting from the generated
      solution.

      Only :tacn:`typeclasses eauto` uses these hints.
      :cmd:`Hint Mode` is especially useful for typeclasses, when one does not want
      to support default instances and wants to avoid ambiguity in general. Setting a parameter
      of a class as an input forces proof search to be driven by that index of the class,
      with ``!`` allowing existentials to appear in the index but not at its head.

   .. note::

      + Multiple modes can be declared for a single identifier.  In that
        case only one mode needs to match the arguments for the hints to be applied.

      + If you want to add hints such as :cmd:`Hint Transparent`,
        :cmd:`Hint Cut`, or :cmd:`Hint Mode`, for typeclass
        resolution, do not forget to put them in the
        ``typeclass_instances`` hint database.

   .. warn:: This hint is not local but depends on a section variable. It will disappear when the section is closed.
      :name: non-local-section-hint

      A hint with a non-local attribute was added inside a section, but it
      refers to a local variable that will go out of scope when closing the
      section. As a result the hint will not survive either.

   .. example:: Logic programming with addition on natural numbers

      This example illustrates the use of modes to control how resolutions
      can be triggered during proof search.

      .. rocqtop:: all reset

         Parameter plus : nat -> nat -> nat -> Prop.
         Create HintDb plus.
         Hint Mode plus ! - - : plus.
         Hint Mode plus - ! - : plus.

      .. rocqtop:: in

         Axiom plus0l : forall m : nat, plus 0 m m.
         Axiom plus0r : forall n : nat, plus n 0 n.
         Axiom plusSl : forall n m r : nat, plus n m r -> plus (S n) m (S r).
         Axiom plusSr : forall n m r : nat, plus n m r -> plus m (S m) (S r).
         Hint Resolve plus0l plus0r plusSl plusSr : plus.

      The previous commands define the addition predicate and set its mode so it
      can resolve goals if and only if one of the first two arguments is headed
      by a constructor or constant. The last argument of the predicate will be
      the inferred result.

      .. rocqtop:: all

         Goal exists x y, plus x y 12.
         Proof. eexists ?[x], ?[y].
            Fail typeclasses eauto with plus.
            instantiate (y := 1).
            typeclasses eauto with plus.
         Defined.

      In the proof script, the first call to :tacn:`typeclasses eauto` fails as the two
      arguments are headed by an existential variable, while when we instantiate the second
      argument with ``1``, typeclass resolution succeeds as the second declared mode is matched,
      and instantiates ``x`` with ``11``.

.. cmd:: Hint Rewrite {? {| -> | <- } } {+ @one_term } {? using @generic_tactic } {? : {+ @ident } }

   :n:`{? using @generic_tactic }`
     If specified, :n:`@generic_tactic` is applied to the generated subgoals, except for the
     main subgoal.

   :n:`{| -> | <- }`
     Arrows specify the orientation; left to right (:n:`->`) or right to left (:n:`<-`).
     If no arrow is given, the default orientation is left to right (:n:`->`).

   Adds the terms :n:`{+ @one_term }` (their types must be
   equalities) to the rewriting bases :n:`{*  @ident }`.
   Note that the rewriting bases are distinct from the :tacn:`auto`
   hint bases and that :tacn:`auto` does not take them into account.

   .. warn:: Implicitly declaring Rewrite hint databases is deprecated.
      :name: implicit-create-rewrite-hint-db

      .. deprecated:: 9.2

      Use :cmd:`Create Rewrite HintDb` first.

   .. cmd:: Print Rewrite HintDb @ident

      This command displays all rewrite hints contained in :n:`@ident`.

.. cmd:: Remove Hints {+ @qualid } {? : {+ @ident } }

   Removes the hints associated with the :n:`{+ @qualid }` in databases
   :n:`{+ @ident}`.  Hints removals within sections are local to the section.
   Note: hints created with :cmd:`Hint Extern` currently
   can't be removed because they aren't associated with names.  The best
   workaround for this is to make the hints
   non-global and carefully select which modules you import.

.. cmd:: Print Hint {? {| * | @reference } }

   :n:`*`
     Display all declared hints.

   :n:`@reference`
     Display all hints associated with the head symbol :n:`@reference`.

   Displays tactics from the hints list.  The default is to show hints that
   apply to the conclusion of the current goal.  The other forms with :n:`*`
   and :n:`@reference` can be used even if no proof is open.

   Each hint has a cost that is a nonnegative
   integer and an optional pattern. The hints with lower cost are tried first.

.. cmd:: Print HintDb @ident

   This command displays all hints from database :n:`@ident`.  Hints are grouped by
   the :term:`head constants <head constant>` of their patterns ("For ... ->").
   The groups are shown ordered alphabetically on the last component of the head
   constant name.   Within each group, hints are shown in the order in which they
   will be tried (first to last).  Note that hints with the same cost are tried in
   reverse of the order they're defined in, i.e., last defined is used first.
   Mode of resolution symbols, :n:`{+ {| + | ! | - } }`, when defined with
   :cmd:`Hint Mode`, appear after the head constant.

.. _tactics-implicit-automation:

Setting implicit automation tactics
-----------------------------------

.. cmd:: Proof with @generic_tactic {? using @section_var_expr }

   Starts a proof in which :token:`generic_tactic` is applied to the active goals
   after each tactic that ends with `...` instead of the usual single period.
   ":n:`@tactic...`" is equivalent to ":n:`@tactic; @generic_tactic.`".

   .. seealso:: :cmd:`Proof` in :ref:`proof-editing-mode`.
