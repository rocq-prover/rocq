Scheme Induction for bool Sort Type.

Scheme Minimality for bool Sort Prop.

Scheme Elimination for nat Sort Prop.

Scheme nat_ind' := Induction for nat Sort Prop.

Inductive even : nat -> Prop := even_O : even 0 | even_S n : odd n -> even (S n)
with odd : nat -> Prop := odd_S n : even n -> odd (S n).

Scheme even_ind' := Minimality for even Sort Prop
with odd_ind' := Minimality for odd Sort Prop.

Inductive A := a with B := b.

Scheme A_ind' := Induction for A Sort Prop
with B_ind' := Induction for B Sort Prop.

Combined Scheme even_odd_ind from even_ind', odd_ind'.
