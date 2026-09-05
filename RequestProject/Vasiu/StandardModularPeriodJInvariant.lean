import RequestProject.Vasiu.StandardModularJLine
import RequestProject.Vasiu.StandardModularEllipticLatticeModuli
import RequestProject.Vasiu.StandardModularPeriodLatticeQuotient
import RequestProject.Vasiu.StandardModularLatticeDiscriminant

/-!
# The `j`-invariant of a complex period lattice

With the lattice discriminant now known to be nonzero
(`StandardModularLatticeDiscriminant.lattice_delta_ne_zero`), every period pair
carries an actual complex **elliptic** Weierstrass model.  This module proves
that this model depends only on the homothety class of the lattice, so it
descends to the represented period-lattice moduli quotient and, through the
`j`-invariant classification of `StandardModularJLine`, to the complex points
of the rational `j`-line.

The mathematical content is the classical weight formula for the Eisenstein
series: if `L.lattice = s • K.lattice` with `s ≠ 0` then `G n L = s⁻ⁿ G n K`,
hence `g₂ L = s⁻⁴ g₂ K` and `g₃ L = s⁻⁶ g₃ K`, which is exactly the
Weierstrass variable change with scaling factor `s`.

Main results:

* `g₂_of_homothety`, `g₃_of_homothety` — the weight formulas;
* `periodEllipticModel_isomorphic_of_isHomothetic` — homothetic lattices give
  variable-change equivalent elliptic models;
* `moduliClass` — the induced map from period-lattice moduli to complex
  elliptic moduli, and `latticeJInvariant` — the resulting `j`-invariant of a
  lattice class.
-/

namespace VasiuICM
namespace StandardModularPeriodJInvariant

open StandardModularJLine
open CanonicalShimuraModel
open StandardModularEllipticLatticeModuli
open StandardModularLatticeDiscriminant

/-! ### The Weierstrass model of a period pair -/

/-- The short Weierstrass model `y² = x³ - (g₂/4) x - (g₃/4)` of a period
pair. -/
noncomputable def periodModel (L : PeriodPair) : WeierstrassCurve ℂ :=
  ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

/-- The period model as an element of the complex elliptic moduli carrier. -/
noncomputable def periodEllipticModel (L : PeriodPair) : ComplexEllipticModel :=
  ⟨periodModel L, periodPair_model_isElliptic L⟩

@[simp] theorem periodEllipticModel_val (L : PeriodPair) :
    (periodEllipticModel L).1 = periodModel L := rfl

/-! ### Weight formulas for the Eisenstein series -/

/-- If the lattice of `L` is `s` times the lattice of `K`, the Eisenstein
series of weight `n` scale by `s⁻ⁿ`. -/
theorem G_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) (n : ℕ) :
    L.G n = (s ^ n)⁻¹ * K.G n := by
  have hfwd : ∀ w : K.lattice, s * (w : ℂ) ∈ L.lattice := fun w => (hmem w).mp w.2
  have hbwd : ∀ l : L.lattice, s⁻¹ * (l : ℂ) ∈ K.lattice := by
    intro l
    refine (hmem _).mpr ?_
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact l.2
  let e : K.lattice ≃ L.lattice :=
    { toFun := fun w => ⟨s * (w : ℂ), hfwd w⟩
      invFun := fun l => ⟨s⁻¹ * (l : ℂ), hbwd l⟩
      left_inv := by
        intro w
        ext
        simp [← mul_assoc, inv_mul_cancel₀ hs]
      right_inv := by
        intro l
        ext
        simp [← mul_assoc, mul_inv_cancel₀ hs] }
  calc L.G n = ∑' l : L.lattice, ((l : ℂ) ^ n)⁻¹ := rfl
    _ = ∑' w : K.lattice, (((e w : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq (fun l : L.lattice => ((l : ℂ) ^ n)⁻¹)).symm
    _ = ∑' w : K.lattice, (s ^ n)⁻¹ * (((w : ℂ)) ^ n)⁻¹ := by
        refine tsum_congr fun w => ?_
        simp only [e, Equiv.coe_fn_mk, mul_pow, mul_inv, mul_comm]
    _ = (s ^ n)⁻¹ * K.G n := tsum_mul_left

theorem g₂_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    L.g₂ = (s ^ 4)⁻¹ * K.g₂ := by
  simp only [PeriodPair.g₂, G_of_homothety hs hmem 4]
  ring

theorem g₃_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    L.g₃ = (s ^ 6)⁻¹ * K.g₃ := by
  simp only [PeriodPair.g₃, G_of_homothety hs hmem 6]
  ring

/-! ### Homothety invariance of the elliptic model -/

/-- Homothetic period lattices carry variable-change equivalent complex
elliptic models. -/
theorem periodEllipticModel_isomorphic_of_isHomothetic {L K : PeriodPair}
    (h : IsHomothetic L K) :
    IsomorphicComplexEllipticModel (periodEllipticModel K) (periodEllipticModel L) := by
  obtain ⟨s, hs, hmem⟩ := h
  refine ⟨⟨Units.mk0 s hs, 0, 0, 0⟩, ?_⟩
  have h₂ := g₂_of_homothety hs hmem
  have h₃ := g₃_of_homothety hs hmem
  have hu : (((Units.mk0 s hs)⁻¹ : ℂˣ) : ℂ) = s⁻¹ := rfl
  ext <;>
    simp only [periodEllipticModel_val, periodModel, hu, h₂, h₃,
      WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆] <;>
    field_simp <;>
    try ring

/-! ### Descent to the moduli quotients -/

/-- The complex elliptic moduli class of a period lattice, well defined on
homothety classes. -/
noncomputable def moduliClass : PeriodLatticeModuli → ComplexEllipticModuli :=
  Quotient.lift (fun L : PeriodPair =>
      Quotient.mk complexEllipticModelSetoid (periodEllipticModel L))
    (by
      intro L K h
      exact Quotient.sound
        (isomorphicComplexEllipticModel_symm
          (periodEllipticModel_isomorphic_of_isHomothetic h)))

@[simp] theorem moduliClass_mk (L : PeriodPair) :
    moduliClass (Quotient.mk periodLatticeSetoid L) =
      Quotient.mk complexEllipticModelSetoid (periodEllipticModel L) := rfl

/-- The `j`-invariant of a complex period lattice, depending only on its
homothety class. -/
noncomputable def latticeJInvariant : PeriodLatticeModuli → ℂ :=
  fun x => moduliJInvariant (moduliClass x)

theorem latticeJInvariant_mk (L : PeriodPair) :
    latticeJInvariant (Quotient.mk periodLatticeSetoid L) =
      letI : (periodModel L).IsElliptic := periodPair_model_isElliptic L
      (periodModel L).j := rfl

/-- The actual complex point of the rational `j`-line attached to a
period-lattice class. -/
noncomputable def jLinePoint (x : PeriodLatticeModuli) :
    RationalComplexPoints jLine :=
  complexPointsEquivModuli.symm (moduliClass x)

@[simp] theorem complexPointsEquivModuli_jLinePoint (x : PeriodLatticeModuli) :
    complexPointsEquivModuli (jLinePoint x) = moduliClass x :=
  complexPointsEquivModuli.apply_symm_apply _

/-! ### The modular quotient side -/

open ModularCurveShimura
open StandardModularEllipticLattice
open StandardModularPeriodLatticeQuotient

/-- The `j`-invariant attached to a represented Hodge point, through its
period lattice. -/
noncomputable def hodgePointJInvariant (J : HodgeDomain) : ℂ :=
  latticeJInvariant (periodLatticeModuliClass J)

theorem hodgePointJInvariant_eq (J : HodgeDomain) :
    hodgePointJInvariant J =
      letI : (periodModel (periodPair J)).IsElliptic :=
        periodPair_model_isElliptic (periodPair J)
      (periodModel (periodPair J)).j := rfl

/-- The represented `j`-invariant is invariant under the exact integral matrix
action on Hodge points. -/
theorem hodgePointJInvariant_integral_invariant
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2) (J : HodgeDomain) :
    hodgePointJInvariant
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) =
      hodgePointJInvariant J := by
  unfold hodgePointJInvariant
  rw [periodLatticeModuliClass_integral_invariant z J]

/-- The `j`-invariant of a represented full-level complex point of the modular
curve, obtained from its period lattice. -/
noncomputable def gl2ZHatLevelJInvariant
    (x : ComplexShimuraPoints StandardModularFullLevelComplexReduction.fullLevel) : ℂ :=
  latticeJInvariant (fullLevelPeriodLatticeModuliClass x)

theorem gl2ZHatLevelJInvariant_identityRepresentative
    (x : ComplexShimuraPoints StandardModularFullLevelComplexReduction.fullLevel) :
    gl2ZHatLevelJInvariant x =
      hodgePointJInvariant
        (StandardModularFullLevelComplexReduction.identityRepresentative x) := rfl

/-- The actual complex point of the rational `j`-line attached to a
represented full-level complex point of the modular curve. -/
noncomputable def gl2ZHatLevelJLinePoint
    (x : ComplexShimuraPoints StandardModularFullLevelComplexReduction.fullLevel) :
    RationalComplexPoints jLine :=
  jLinePoint (fullLevelPeriodLatticeModuliClass x)

end StandardModularPeriodJInvariant
end VasiuICM
