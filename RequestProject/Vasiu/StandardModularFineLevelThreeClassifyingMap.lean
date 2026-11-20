import Mathlib.Algebra.Algebra.Hom.Rat
import RequestProject.Vasiu.StandardModularFineLevelThreeScheme
import RequestProject.Vasiu.LevelThreeNormalForm

/-!
# The classifying map of a marked level-three family

Let `A` be a `ℚ`-algebra and let `M` be marked level-three data over `A`: an
elliptic Weierstrass curve `W` over `A` together with two affine points of exact
order three whose `x`-coordinates differ by a unit.

`RequestProject/Vasiu/LevelThreeNormalForm.lean` constructs, out of `M` alone, a
change of variables `M.normalize` and parameters `M.paramB`, `M.paramC` bringing
`W` to the shape of the universal family.  This module turns those parameters
into an actual `ℚ`-algebra homomorphism

`classify M : CoordinateRing →ₐ[ℚ] A`

out of the fixed fine level-three coordinate ring, and proves the **pullback
identification**

`M.normalize • M.W = universalCurve.map (classify M)`,

together with the identification of both marked points with the pullbacks of the
two universal sections `(0,0)` and `(C, B + C)`.

Nothing is supplied by the caller: neither `(B, C)`, nor a coordinate-ring map,
nor a normalization, nor an isomorphism to the universal family.  All of them are
constructed from `(W, P, Q)`.

## Main declarations

* `VasiuICM.StandardModularFineLevelThreeScheme.classify`;
* `VasiuICM.StandardModularFineLevelThreeScheme.classify_b`, `classify_c`;
* `VasiuICM.StandardModularFineLevelThreeScheme.normalize_eq_map`;
* `VasiuICM.StandardModularFineLevelThreeScheme.classify_firstLevelPoint`,
  `classify_secondLevelPoint`.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

variable {A : Type*} [CommRing A] [Algebra ℚ A] (M : MarkedLevelThree A)

/-! ## From the constructed parameters to a map out of the coordinate ring -/

/-- Evaluation of the polynomial ring at the constructed parameters. -/
def classifyPoly : PolynomialRing →ₐ[ℚ] A :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then M.paramB else M.paramC

@[simp] theorem classifyPoly_b : classifyPoly M bPolynomial = M.paramB := by
  simp [classifyPoly, bPolynomial]

@[simp] theorem classifyPoly_c : classifyPoly M cPolynomial = M.paramC := by
  simp [classifyPoly, cPolynomial, (by decide : (1 : Fin 2) ≠ 0)]

theorem classifyPoly_levelRelation : classifyPoly M levelRelation = 0 := by
  simp only [levelRelation, map_sub, map_pow, map_add, classifyPoly_b, classifyPoly_c]
  rw [M.paramCube]
  ring

/-- The induced map on the affine quotient ring. -/
def classifyAffine : AffineRing →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ levelIdeal (classifyPoly M) (by
    intro f hf
    rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
    simp [classifyPoly_levelRelation])

@[simp] theorem classifyAffine_bBase : classifyAffine M bBase = M.paramB := by
  simp [classifyAffine, bBase]

@[simp] theorem classifyAffine_cBase : classifyAffine M cBase = M.paramC := by
  simp [classifyAffine, cBase]

theorem classifyAffine_a1Base : classifyAffine M a1Base = 3 * M.paramC - 1 := by
  simp [a1Base, map_ofNat]

theorem classifyAffine_a3Base :
    classifyAffine M a3Base
      = -3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC := by
  simp [a3Base, map_ofNat]

theorem classifyAffine_smoothFactorBase :
    classifyAffine M smoothFactorBase
      = (3 * M.paramC - 1) ^ 3
        - 27 * (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) := by
  simp only [smoothFactorBase, map_sub, map_pow, map_mul, map_ofNat,
    classifyAffine_a1Base, classifyAffine_a3Base]

theorem classifyAffine_denominatorBase_isUnit :
    IsUnit (classifyAffine M denominatorBase) := by
  simp only [denominatorBase, map_mul, classifyAffine_cBase, classifyAffine_a3Base,
    classifyAffine_smoothFactorBase]
  exact (M.paramC_isUnit.mul M.param_a3_isUnit).mul M.param_smooth_isUnit

/-- **The classifying map of the marked family**, a `ℚ`-algebra homomorphism out of
the fixed fine level-three coordinate ring. -/
def classify : CoordinateRing →ₐ[ℚ] A :=
  RingHom.toRatAlgHom
    (IsLocalization.Away.lift (S := CoordinateRing) denominatorBase
      (g := (classifyAffine M).toRingHom) (classifyAffine_denominatorBase_isUnit M))

theorem classify_algebraMap (z : AffineRing) :
    classify M (algebraMap AffineRing CoordinateRing z) = classifyAffine M z := by
  show IsLocalization.Away.lift (S := CoordinateRing) denominatorBase
      (g := (classifyAffine M).toRingHom) (classifyAffine_denominatorBase_isUnit M)
      (algebraMap AffineRing CoordinateRing z) = _
  exact IsLocalization.Away.lift_eq denominatorBase
    (classifyAffine_denominatorBase_isUnit M) z

@[simp] theorem classify_b : classify M b = M.paramB := by
  rw [b, classify_algebraMap, classifyAffine_bBase]

@[simp] theorem classify_c : classify M c = M.paramC := by
  rw [c, classify_algebraMap, classifyAffine_cBase]

@[simp] theorem classify_a1 : classify M a1 = 3 * M.paramC - 1 := by
  rw [a1, classify_algebraMap, classifyAffine_a1Base]

@[simp] theorem classify_a3 :
    classify M a3 = -3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC := by
  rw [a3, classify_algebraMap, classifyAffine_a3Base]

/-! ## The pullback identification -/

/-- The universal family pulled back along the classifying map is exactly the
normalized marked curve. -/
theorem classify_universalCurve :
    universalCurve.map (classify M : CoordinateRing →+* A)
      = normalForm (3 * M.paramC - 1)
          (-3 * M.paramC ^ 2 - M.paramB - 3 * M.paramB * M.paramC) := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, universalCurve, normalForm_a₁,
      normalForm_a₂, normalForm_a₃, normalForm_a₄, normalForm_a₆, map_zero]
  · exact classify_a1 M
  · exact classify_a3 M

/-- **Pullback identification of the elliptic family.**  The change of variables
constructed from the marked data identifies the marked curve with the pullback of
the fixed universal family along the constructed classifying map. -/
theorem normalize_eq_map :
    M.normalize • M.W = universalCurve.map (classify M : CoordinateRing →+* A) := by
  rw [M.normalize_smul, classify_universalCurve]

/-- **Pullback identification of the first marked section.** -/
theorem classify_firstLevelPoint :
    vcX M.normalize M.x₁ = classify M firstLevelPoint.1 ∧
      vcY M.normalize M.x₁ M.y₁ = classify M firstLevelPoint.2 := by
  refine ⟨?_, ?_⟩
  · rw [M.normalize_first.1]
    show (0 : A) = classify M 0
    rw [map_zero]
  · rw [M.normalize_first.2]
    show (0 : A) = classify M 0
    rw [map_zero]

/-- **Pullback identification of the second marked section.** -/
theorem classify_secondLevelPoint :
    vcX M.normalize M.x₂ = classify M secondLevelPoint.1 ∧
      vcY M.normalize M.x₂ M.y₂ = classify M secondLevelPoint.2 := by
  refine ⟨?_, ?_⟩
  · rw [M.normalize_second.1]
    show M.paramC = classify M c
    rw [classify_c]
  · rw [M.normalize_second.2]
    show M.paramB + M.paramC = classify M (b + c)
    rw [map_add, classify_b, classify_c]

end

end StandardModularFineLevelThreeScheme
end VasiuICM
