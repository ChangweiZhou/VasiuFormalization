import RequestProject.Vasiu.DeuringThreePositiveKernelSection
import RequestProject.Vasiu.WeierstrassCubicAffineSectionTangent
import RequestProject.Crystalline.IntrinsicTorsionDivisibility

/-! The two literal affine kernel sections are killed by native tripling.
This follows from the actual tangent formula 2P=-P, not from counting points. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local notation "G" => projectiveCommGroupScheme (sourceCurve a b)
local notation "S" => Spec (CommRingCat.of K)

theorem positiveKernelSection_double :
    affineAlgSectionPair (sourceCurve a b) (positiveKernelAffineMap a b)
      (positiveKernelAffineMap a b) ≫ projectiveAddition (sourceCurve a b) =
      negativeKernelSection a b := by
  apply affineAlgSection_double_tangent (sourceCurve a b)
    (positiveKernelAffineMap a b) (negativeKernelAffineMap a b)
  · simp only [positiveKernelAffineMap_X, positiveKernelAffineMap_Y]
    change IsUnit (2 * (0 : K) + a * 0 + b)
    simpa only [mul_zero, zero_add] using! (source_elliptic_units a b).1
  · simp only [positiveKernelAffineMap_X, positiveKernelAffineMap_Y, negativeKernelAffineMap_X]
    dsimp only [sourceCurve]
    ring
  · simp only [positiveKernelAffineMap_X, positiveKernelAffineMap_Y,
      negativeKernelAffineMap_X, negativeKernelAffineMap_Y]
    dsimp only [sourceCurve]
    ring

def positiveKernelRepresentedSection : Over.mk (𝟙 S) ⟶ (G).overObj :=
  Over.homMk (positiveKernelSection a b)
    (affineAlgSection_over (sourceCurve a b) (positiveKernelAffineMap a b))

def negativeKernelRepresentedSection : Over.mk (𝟙 S) ⟶ (G).overObj :=
  Over.homMk (negativeKernelSection a b)
    (affineAlgSection_over (sourceCurve a b) (negativeKernelAffineMap a b))

theorem positiveKernelRepresentedSection_inv :
    (positiveKernelRepresentedSection a b)⁻¹ = negativeKernelRepresentedSection a b := by
  apply Over.OverMorphism.ext
  exact positiveKernelSection_negation a b

theorem positiveKernelRepresentedSection_square :
    positiveKernelRepresentedSection a b * positiveKernelRepresentedSection a b =
      negativeKernelRepresentedSection a b := by
  apply Over.OverMorphism.ext
  exact positiveKernelSection_double a b

theorem positiveKernelRepresentedSection_cube :
    positiveKernelRepresentedSection a b ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
    positiveKernelRepresentedSection_square, ← positiveKernelRepresentedSection_inv,
    inv_mul_cancel]

theorem negativeKernelRepresentedSection_cube :
    negativeKernelRepresentedSection a b ^ 3 = 1 := by
  rw [← positiveKernelRepresentedSection_inv, inv_pow,
    positiveKernelRepresentedSection_cube, inv_one]

@[reassoc] theorem positiveKernelSection_mulByThree :
    positiveKernelSection a b ≫ (G).mulByN 3 = yOriginSection (sourceCurve a b) := by
  have hp : positiveKernelRepresentedSection a b ≫ (G).mulByNOver 3 = 1 := by
    rw [CommGroupSchemeOver.mulByNOver, MonObj.comp_pow, Category.comp_id,
      positiveKernelRepresentedSection_cube]
  exact congrArg (fun f => f.left) hp

@[reassoc] theorem negativeKernelSection_mulByThree :
    negativeKernelSection a b ≫ (G).mulByN 3 = yOriginSection (sourceCurve a b) := by
  have hp : negativeKernelRepresentedSection a b ≫ (G).mulByNOver 3 = 1 := by
    rw [CommGroupSchemeOver.mulByNOver, MonObj.comp_pow, Category.comp_id,
      negativeKernelRepresentedSection_cube]
  exact congrArg (fun f => f.left) hp

#print axioms positiveKernelSection_double
#print axioms positiveKernelSection_mulByThree
#print axioms negativeKernelSection_mulByThree
end VasiuICM.DeuringThreeCandidate
