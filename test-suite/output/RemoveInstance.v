Class X := {}.

Instance bli : X := {}.

Print Instances X.

Remove Hints bli : typeclass_instances.

Goal True. Proof. idtac "removed". Abort.

Print Instances X.
