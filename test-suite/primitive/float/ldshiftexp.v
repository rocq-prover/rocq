Require Import PrimInt63 PrimFloat.

Open Scope float_scope.

Check (eq_refl 0 : ldshiftexp 1 0%uint63 = 0).
Check (eq_refl 0 <: ldshiftexp 1 0%uint63 = 0).
Check (eq_refl 0.5 : ldshiftexp 1 2100%uint63 = 0.5).
Check (eq_refl 0.5 <: ldshiftexp 1 2100%uint63 = 0.5).
Check (eq_refl 1 : ldshiftexp 1 2101%uint63 = 1).
Check (eq_refl 1 <: ldshiftexp 1 2101%uint63 = 1).
Check (eq_refl 2 : ldshiftexp 1 2102%uint63 = 2).
Check (eq_refl 2 <: ldshiftexp 1 2102%uint63 = 2).
Check (eq_refl infinity : ldshiftexp 1 4202%uint63 = infinity).
Check (eq_refl infinity <: ldshiftexp 1 4202%uint63 = infinity).
Check (eq_refl infinity : ldshiftexp 1 4203%uint63 = infinity).
Check (eq_refl infinity <: ldshiftexp 1 4203%uint63 = infinity).
Check (eq_refl infinity : ldshiftexp 1 9223372036854775807%uint63 = infinity).
Check (eq_refl infinity <: ldshiftexp 1 9223372036854775807%uint63 = infinity).
Check (eq_refl infinity : ldshiftexp infinity 2100%uint63 = infinity).
Check (eq_refl infinity <: ldshiftexp infinity 2100%uint63 = infinity).
Check (eq_refl nan : ldshiftexp nan 2102%uint63 = nan).
Check (eq_refl nan <: ldshiftexp nan 2102%uint63 = nan).
Check (eq_refl 0 : ldshiftexp 0 4203%uint63 = 0).
Check (eq_refl 0 <: ldshiftexp 0 4203%uint63 = 0).
Check (eq_refl (-0) : ldshiftexp (-0) 4203%uint63 = -0).
Check (eq_refl (-0) <: ldshiftexp (-0) 4203%uint63 = -0).
