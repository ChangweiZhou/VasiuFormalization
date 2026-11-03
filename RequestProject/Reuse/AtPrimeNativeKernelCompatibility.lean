import RequestProject.Reuse.AtPrimeNativeOverlapTransitionReadbacks
import RequestProject.Reuse.NativePatchKernelEquiv
import RequestProject.Reuse.NativePairPreimageCover
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

theorem atPrimeNativeTransition_compatible_iff :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayRightAlgebra x y
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
      (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
    ∀ (s : Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)) (t : Γ(D,g ⁻¹ᵁ pairRightAffine A x y)),
      atPrimeNativeOverlapTransition R q x y g (1 ⊗ₜ[Localization.Away x] s) =
        1 ⊗ₜ[Localization.Away y] t ↔
      (D.presheaf.map (homOfLE (show (g ⁻¹ᵁ pairLeftAffine A x y) ⊓
        (g ⁻¹ᵁ pairRightAffine A x y) ≤ g ⁻¹ᵁ pairLeftAffine A x y from inf_le_left)).op).hom s =
      (D.presheaf.map (homOfLE (show (g ⁻¹ᵁ pairLeftAffine A x y) ⊓
        (g ⁻¹ᵁ pairRightAffine A x y) ≤ g ⁻¹ᵁ pairRightAffine A x y from inf_le_right)).op).hom t := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := awayRightAlgebra x y
  letI := awayLeftAlgebra x y
  letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
    (Localization.Away x) (atPrimeLeftChartValue R q x y)
  letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
    (Localization.Away y) (atPrimeRightChartValue R q x y)
  letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
    (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
  dsimp only
  intro s t
  rw [← (atPrimeRightOverlapComparison R q x y g).injective.eq_iff]
  rw [atPrimeNativeOverlapTransition_left, atPrimeRightOverlapComparison_tmul]
  simp only [Algebra.smul_def, map_one, one_mul]
  exact nativeRestriction_eq_iff_intersection _ _ _ _ _
    (pairPreimageOverlap_eq A x y g) s t
end VasiuICM
#print axioms VasiuICM.atPrimeNativeTransition_compatible_iff
