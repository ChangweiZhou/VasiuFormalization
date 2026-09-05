import RequestProject.Vasiu.StandardModularPeriodJInvariant
import RequestProject.Vasiu.PeriodLatticeRigidity

/-!
# Injectivity of the `j`-invariant of a complex period lattice

`StandardModularPeriodJInvariant` attaches to every period-lattice homothety class an
actual complex elliptic model and hence a `j`-invariant.  This module proves the
**injectivity** half of the classical comparison: period lattices with the same
`j`-invariant are homothetic, so

`latticeJInvariant : PeriodLatticeModuli → ℂ`

is injective and `moduliClass : PeriodLatticeModuli → ComplexEllipticModuli` is an
injection of the lattice quotient into complex elliptic moduli.

The proof combines three inputs:

* `StandardModularJLine.moduliJInvariant_injective` — over `ℂ` equal `j`-invariants give
  an actual Weierstrass variable change;
* `PeriodLatticeRigidity.variableChange_short` — a variable change between two short
  models is a pure scaling `a₄ ↦ u⁻⁴ a₄`, `a₆ ↦ u⁻⁶ a₆`;
* `PeriodLatticeRigidity.lattice_eq_of_invariants_eq` — a period lattice is determined by
  `g₂` and `g₃`.

Surjectivity of `latticeJInvariant` (the uniformization half) is **not** claimed here.

Main results:

* `isHomothetic_of_isomorphicModel` — variable-change equivalent period models come from
  homothetic lattices;
* `moduliClass_injective`, `latticeJInvariant_injective`;
* `latticeJInvariant_eq_iff_isHomothetic`;
* `gl2ZHatLevelJInvariant_eq_iff` — on the represented full-level complex quotient, equality
  of `j`-invariants is exactly equality of period-lattice classes.
-/

namespace VasiuICM
namespace StandardModularLatticeJRigidity

open StandardModularJLine
open StandardModularEllipticLatticeModuli
open StandardModularPeriodJInvariant
open PeriodLatticeRigidity

/-- The weight-four invariant of a scaled period pair. -/
theorem g₂_scalePair (s : ℂ) (hs : s ≠ 0) (K : PeriodPair) :
    (scalePair s hs K).g₂ = (s ^ 4)⁻¹ * K.g₂ :=
  g₂_of_homothety hs (fun w => mem_scalePair_iff s hs K w)

/-- The weight-six invariant of a scaled period pair. -/
theorem g₃_scalePair (s : ℂ) (hs : s ≠ 0) (K : PeriodPair) :
    (scalePair s hs K).g₃ = (s ^ 6)⁻¹ * K.g₃ :=
  g₃_of_homothety hs (fun w => mem_scalePair_iff s hs K w)

/-- If the short Weierstrass models of two period lattices are variable-change
equivalent, then the lattices are homothetic. -/
theorem isHomothetic_of_isomorphicModel {L K : PeriodPair}
    (h : IsomorphicComplexEllipticModel (periodEllipticModel L) (periodEllipticModel K)) :
    IsHomothetic L K := by
  obtain ⟨C, hC⟩ := h
  set u : ℂ := ((C.u⁻¹ : ℂˣ) : ℂ) with hu
  have hune : u ≠ 0 := Units.ne_zero _
  have hC' : C • (⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩ : WeierstrassCurve ℂ) =
      ⟨0, 0, 0, -K.g₂ / 4, -K.g₃ / 4⟩ := hC
  obtain ⟨h₄, h₆⟩ := variableChange_short C (-L.g₂ / 4) (-L.g₃ / 4) (-K.g₂ / 4) (-K.g₃ / 4) hC'
  have h₂ : K.g₂ = u ^ 4 * L.g₂ := by linear_combination -4 * h₄
  have h₃ : K.g₃ = u ^ 6 * L.g₃ := by linear_combination -4 * h₆
  have hg₂ : L.g₂ = (scalePair u hune K).g₂ := by
    rw [g₂_scalePair, h₂, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hune), one_mul]
  have hg₃ : L.g₃ = (scalePair u hune K).g₃ := by
    rw [g₃_scalePair, h₃, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hune), one_mul]
  have hlat : L.lattice = (scalePair u hune K).lattice :=
    lattice_eq_of_invariants_eq L (scalePair u hune K) hg₂ hg₃
  refine ⟨u, hune, fun w => ?_⟩
  rw [hlat]
  exact mem_scalePair_iff u hune K w

/-- The period-lattice moduli quotient injects into complex elliptic moduli. -/
theorem moduliClass_injective : Function.Injective moduliClass := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ L =>
    induction y using Quotient.inductionOn with
    | _ K =>
      rw [moduliClass_mk, moduliClass_mk] at h
      exact Quotient.sound (isHomothetic_of_isomorphicModel (Quotient.exact h))

/-- **The `j`-invariant separates complex period lattices up to homothety.** -/
theorem latticeJInvariant_injective : Function.Injective latticeJInvariant :=
  fun _ _ h => moduliClass_injective (moduliJInvariant_injective h)

/-- Two period pairs have the same lattice `j`-invariant exactly when they are
homothetic. -/
theorem latticeJInvariant_eq_iff_isHomothetic (L K : PeriodPair) :
    latticeJInvariant (Quotient.mk periodLatticeSetoid L) =
        latticeJInvariant (Quotient.mk periodLatticeSetoid K) ↔ IsHomothetic L K := by
  constructor
  · intro h
    exact Quotient.exact (latticeJInvariant_injective h)
  · intro h
    exact congrArg latticeJInvariant (Quotient.sound h)

open ModularCurveShimura
open StandardModularEllipticLattice
open StandardModularPeriodLatticeQuotient

/-- Two represented Hodge points have the same `j`-invariant exactly when their period
lattices are homothetic. -/
theorem hodgePointJInvariant_eq_iff (J J' : HodgeDomain) :
    hodgePointJInvariant J = hodgePointJInvariant J' ↔
      IsHomothetic (periodPair J) (periodPair J') :=
  latticeJInvariant_eq_iff_isHomothetic _ _

/-- On the represented full-level complex quotient, equality of `j`-invariants is exactly
equality of the attached period-lattice classes. -/
theorem gl2ZHatLevelJInvariant_eq_iff
    (x y : ComplexShimuraPoints StandardModularFullLevelComplexReduction.fullLevel) :
    gl2ZHatLevelJInvariant x = gl2ZHatLevelJInvariant y ↔
      fullLevelPeriodLatticeModuliClass x = fullLevelPeriodLatticeModuliClass y := by
  constructor
  · exact fun h => latticeJInvariant_injective h
  · exact fun h => congrArg latticeJInvariant h

end StandardModularLatticeJRigidity
end VasiuICM
