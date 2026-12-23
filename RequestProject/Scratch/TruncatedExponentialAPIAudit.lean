import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib

/-!
Compilation probes for the finite-sum and unit APIs used by the integral
truncated-exponential step of Proposition `prop:lie-recovery`, §3.2 of
`Vasiu_integral_models_streamlined.tex`.
-/

#check Nat.factorial
-- The requested names `Nat.factorial_lt_prime` and `Nat.coprime_factorial` are
-- absent in pinned Mathlib; see `ROOT_SL2_TRUNCATED_EXPONENTIAL_AUDIT.md`.
#check IsUnit
#check IsUnit.unit
#check Units.inv
#check Finset.range
#check Finset.sum_mul
#check Finset.mul_sum
#check Finset.sum_mul_sum
-- The requested name `LinearMap.one` is absent; `Module.End R M` has `One`.
#check Module.End
#check pow_succ
#check Commute
#check Commute.add_pow
#check Nat.choose
#check Nat.choose_mul_factorial_mul_factorial

-- Additional APIs actually used by the formalization.
#check Finset.antidiagonal
#check Finset.HasAntidiagonal.antidiagonal.fst_le
#check Finset.HasAntidiagonal.antidiagonal.snd_le
#check Nat.exists_eq_add_of_le
#check LinearEquiv.ofLinear
#check IsUnit.unit_spec
