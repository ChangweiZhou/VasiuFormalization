import RequestProject.Verified.GenericKummer
import RequestProject.Verified.KummerEtale

/-!
# The restricted local going-up theorem over concrete rings (§10, completion standard)

This file assembles the local vertical slice of Vasiu `Va2_2003.tex` §6.8.1 into a
single theorem over *concrete rings* (`local_kummer_going_up`), realizing the
completion standard of the iteration:

```text
generic point of an integral Kummer cover lifts over Frac(R)
    ⇓  (Priority B: generic_kummer_root_forces_exponent_zero,
        via Priority A integrality over the integrally closed DVR R)
a = 0
    ⇓  (Priority D: kummerAlgebra_isEtale_of_exponent_zero, tame hypothesis ℓ a unit)
R[Z]/(Z^ℓ - u·π^a) is finite étale over R.
```

This is **not** a claim about smoothness of an abstract scheme `N₁` or its
extension property; those remain global statements (see
`RequestProject.Conditional.GoingUp`).  It proves only the local algebraic
mechanism used inside Vasiu's tame going-up argument.
-/

open Polynomial

namespace VasiuICM.Verified

/-- **Restricted local going-up theorem (§10; Vasiu `Va2_2003.tex` §6.8.1).**

Let `R` be an integrally closed discrete valuation ring, `π` a uniformizer, `u` a
unit, `0 < ℓ` and `a < ℓ`, and assume the tame hypothesis that `ℓ` is a unit in
`R` (the algebraic form of `ℓ ≠ p`).  Suppose the generic point of the integral
Kummer cover lifts over the fraction field `K = Frac(R)`: there is `b ∈ K` with
`b^ℓ = u·π^a`.

Then the local Kummer cover `R[Z]/(Z^ℓ - u·π^a)` is finite étale over `R`.

The proof runs the full local slice:

* the generic root `b ∈ K` is integral over `R` (root of a monic polynomial),
  hence lies in `R` because `R` is integrally closed (Priority A machinery inside
  `generic_kummer_root_forces_exponent_zero`);
* the resulting DVR-valued root forces the ramification exponent `a = 0`
  (Priority B, `generic_kummer_root_forces_exponent_zero`);
* with `a = 0` the cover is `R[Z]/(Z^ℓ - u)`, which is finite étale because `u`
  and `ℓ` are units (Priority D, `kummerAlgebra_isEtale_of_exponent_zero`). -/
theorem local_kummer_going_up
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π u : R} (hπ : Irreducible π) (hu : IsUnit u)
    {ℓ a : ℕ} (hℓpos : 0 < ℓ) (halt : a < ℓ) (hℓunit : IsUnit (ℓ : R))
    (hGenericLift : ∃ b : FractionRing R,
      b ^ ℓ =
        algebraMap R (FractionRing R) u * algebraMap R (FractionRing R) π ^ a) :
    Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (u * π ^ a))) := by
  obtain ⟨b, hb⟩ := hGenericLift
  -- Priority B (through Priority A): the generic lift forces the exponent to vanish.
  have ha : a = 0 := generic_kummer_root_forces_exponent_zero hπ hu hℓpos halt b hb
  -- With `a = 0` the cover is `Z^ℓ - u`, which is finite étale (Priority D).
  subst ha
  rw [pow_zero, mul_one]
  exact kummerAlgebra_isEtale_of_exponent_zero hu hℓpos hℓunit

end VasiuICM.Verified
