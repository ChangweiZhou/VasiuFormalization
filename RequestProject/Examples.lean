import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import RequestProject.Conditional.GoingUp
import RequestProject.Verified.LocalGoingUp

/-!
# Tests: the §6.8.1 local Kummer slice over the concrete DVR `ℤ_[5]`

This file exercises the genuine verified theorems of `RequestProject.Verified`
over an **actual discrete valuation ring**, the `5`-adic integers `ℤ_[5]`
(`PadicInt`, a concrete `IsDiscreteValuationRing`), and demonstrates that the
Kummer valuation theorem is invoked by the going-up dependency chain.

Nothing here is `sorry`; every example is a checked Lean term.

The tests split into:

* **genuinely non-vacuous algebraic tests** (§13 of the iteration request):
  contradiction of a generic root of `z³ = 5²`, non-existence of a generic root
  of `z² = 5`, finite étaleness of `ℤ_5[Z]/(Z³ - u)`, and the fact that `5` is
  *not* a unit in `ℤ_[5]` (so the tame hypothesis correctly forbids `Z⁵ - u`);
* **dependency-chain wiring tests**: a toy `LocalKummerData` and an end-to-end
  instantiation of the conditional going-up theorem on fully concrete inputs.
-/

open CategoryTheory Polynomial

namespace VasiuICM.Examples

open Kummer Verified

/-- `Fact` instance so the `ℤ_[5]` notation resolves. -/
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The uniformizer `5` of `ℤ_[5]` is irreducible. -/
theorem irreducible_five : Irreducible (5 : ℤ_[5]) := by
  rw [show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num]; exact PadicInt.irreducible_p

/-- `3` is a unit in `ℤ_[5]` (it is prime-to-`5`), the tame hypothesis for `ℓ = 3`. -/
theorem isUnit_three : IsUnit (3 : ℤ_[5]) := by
  rw [PadicInt.isUnit_iff, show (3 : ℤ_[5]) = ((3 : ℕ) : ℤ_[5]) by norm_num,
    PadicInt.norm_natCast_eq_one_iff]; decide

/-- **`5` is NOT a unit in `ℤ_[5]`.**  Since `5 = p` is the uniformizer, the tame
hypothesis `IsUnit (ℓ : ℤ_[5])` fails for `ℓ = 5`; this is exactly why the Kummer
étale theorem may not be applied to `Z⁵ - u` over `ℤ_[5]` (§13, final test). -/
theorem not_isUnit_five : ¬ IsUnit (5 : ℤ_[5]) := by
  rw [PadicInt.isUnit_iff, show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num,
    PadicInt.norm_natCast_eq_one_iff]; decide

/-! ## Genuinely non-vacuous algebraic tests (§13) -/

/-- **Test 1 (§13.1).**  A generic root in `FractionRing ℤ_[5]` of `z³ = 5²`
leads to a contradiction: the fraction-field Kummer theorem forces the exponent
`2` to vanish, which is absurd. -/
example (b : FractionRing ℤ_[5])
    (hb : b ^ 3 = algebraMap ℤ_[5] (FractionRing ℤ_[5]) 1 *
      algebraMap ℤ_[5] (FractionRing ℤ_[5]) 5 ^ 2) : False := by
  have := generic_kummer_root_forces_exponent_zero irreducible_five isUnit_one
    (by norm_num) (show (2 : ℕ) < 3 by norm_num) b hb
  omega

/-- **Test 2 (§13.2).**  A generic root of `z² = 5` cannot exist in
`FractionRing ℤ_[5]`: this is the degree-`2` ramified Kummer cover, ruled out over
the fraction field. -/
example : ¬ ∃ b : FractionRing ℤ_[5],
    b ^ 2 = algebraMap ℤ_[5] (FractionRing ℤ_[5]) 5 := by
  rintro ⟨b, hb⟩
  have hb' : b ^ 2 = algebraMap ℤ_[5] (FractionRing ℤ_[5]) 1 *
      algebraMap ℤ_[5] (FractionRing ℤ_[5]) 5 ^ 1 := by simpa using! hb
  have := generic_kummer_root_forces_exponent_zero irreducible_five isUnit_one
    (by norm_num) (show (1 : ℕ) < 2 by norm_num) b hb'
  omega

/-- **Test 3 (§13.3).**  The Kummer algebra `ℤ_5[Z]/(Z³ - u)` is finite étale over
`ℤ_[5]` whenever `u` is a unit, because `3` is invertible in `ℤ_[5]` (the tame
condition). -/
example (u : ℤ_[5]) (hu : IsUnit u) :
    Algebra.Etale ℤ_[5] (AdjoinRoot (X ^ 3 - C u)) :=
  kummerAlgebra_isEtale_of_exponent_zero hu (by norm_num) isUnit_three

/-- **Test 4 (§13.4).**  `Z⁵ - u` must NOT be passed to the tame Kummer étale
theorem over `ℤ_[5]`: the theorem's tame hypothesis `IsUnit (ℓ : ℤ_[5])` at
`ℓ = 5` is `IsUnit (5 : ℤ_[5])`, which is *false*.  This verifies that the formal
statement correctly encodes the prime-to-`p` condition `ℓ ≠ p`. -/
example : ¬ IsUnit ((5 : ℕ) : ℤ_[5]) := by
  rw [show ((5 : ℕ) : ℤ_[5]) = (5 : ℤ_[5]) by norm_num]; exact not_isUnit_five

/-! ## The value-group index computes correctly on concrete Kummer data -/

/-- `z³ = u p²` has expected value-group index `3 = 3/gcd(3,2)`. -/
example : kummerValueGroupIndex 3 2 = 3 := by
  rw [kummerValueGroupIndex_eq 3 2 (by norm_num)]; decide

/-- `z⁵ = u p³` has nontrivial expected value-group index. -/
example : kummerValueGroupIndex 5 3 ≠ 1 := by
  rw [Ne, kummerValueGroupIndex_eq_one_iff 5 3 (by norm_num) (by norm_num)]; decide

/-! ## Dependency-chain wiring tests

The following are **dependency-chain wiring tests** (as labelled in §13), not
non-vacuous mathematical assertions: they check that the refactored
`LocalKummerData` and the conditional going-up theorem type-check and correctly
route through the verified Kummer slice.  `Healthy := fun _ => False` (so EP holds
vacuously) and `Smooth := fun _ => True` make the geometric inputs trivial. -/

/-- A toy local Kummer datum over the actual DVR `ℤ_[5]`: degree `ℓ = 3`,
uniformizer `5`, one component with unit `1` and vanishing Kummer exponent. -/
noncomputable def toyCover : LocalKummerData ℤ_[5] where
  π := (5 : ℤ_[5])
  hπ := irreducible_five
  ℓ := 3
  hℓ := by norm_num
  hℓ_unit := isUnit_three
  Pt := Unit
  Comp := Unit
  InComponent := fun _ _ => True
  uAt := fun _ => 1
  huAt := fun _ => isUnit_one
  exponent := fun _ => 0
  hexponent := fun _ => by norm_num

/-- **Wiring test.**  Generic component lifting — supplying an actual root
`b = 1 ∈ Frac(ℤ_[5])` of the local Kummer equation — forces the toy cover to be
unramified along every component, proved by `no_vertical_ramification`, which
invokes the §6.8.1 fraction-field theorem. -/
example : ∀ C : toyCover.Comp, toyCover.UnramifiedComp C :=
  no_vertical_ramification toyCover
    (fun _ => ⟨(), 1, trivial, by simp [toyCover]⟩)

/-- **Wiring test.**  The local cover on each component of the toy datum is finite
étale, via `componentKummerAlgebra_etale` (which chains generic lift ⇒ exponent
zero ⇒ finite étale through `Verified.local_kummer_going_up`). -/
example : Algebra.Etale ℤ_[5]
    (AdjoinRoot (X ^ toyCover.ℓ -
      C (toyCover.uAt () * toyCover.π ^ (toyCover.exponent ())))) :=
  toyCover.componentKummerAlgebra_etale (b := 1) (by simp [toyCover])

/-- **Wiring test (end-to-end).**  The conditional going-up theorem
`tame_going_up_of_density_purity_and_descent` — and hence, transitively,
`generic_kummer_root_forces_exponent_zero` — applied to fully concrete inputs
(the actual DVR `ℤ_[5]`, a genuine generic root) to conclude the going-up
property.  `Sch = Gen = Type`, `genFib = 𝟭`, `Healthy = ⊥`, `Smooth = ⊤`. -/
example :
    Conditional.GoingUp (Sch := Type) (Gen := Type) (𝟭 Type) (fun _ => False)
      (fun _ => True) (PUnit : Type) (PUnit : Type) :=
  Conditional.tame_going_up_of_density_purity_and_descent (𝟭 Type) (fun _ => False)
    (fun _ => True) (PUnit : Type) toyCover
    (fun _ => ⟨(), 1, trivial, by simp [toyCover]⟩)
    (fun _ => trivial)
    (fun _ _ hY => hY.elim)
    (Iso.refl _)

end VasiuICM.Examples
