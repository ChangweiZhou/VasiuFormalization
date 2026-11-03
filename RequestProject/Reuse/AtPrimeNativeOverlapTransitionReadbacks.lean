import RequestProject.Reuse.AtPrimeNativeOverlapReadbacks
import RequestProject.Reuse.AtPrimeNativeOverlapTransition
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]


theorem atPrimeNativeOverlapTransition_left :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayRightAlgebra x y
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
      (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
    ∀ (c : Localization.Away (x*y)) (v : Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)),
      atPrimeRightOverlapComparison R q x y g
        ((atPrimeNativeOverlapTransition R q x y g)
          (c ⊗ₜ[Localization.Away x] v)) =
        c • (show Γ(D,g ⁻¹ᵁ pairOverlapAffine A x y) from (D.presheaf.map (homOfLE (g.preimage_mono
          ((pairOpen A x y).ι.preimage_mono
            ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left)))).op).hom v) := by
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
  intro c v
  change (atPrimeRightOverlapComparison R q x y g)
    ((atPrimeRightOverlapComparison R q x y g).symm
      ((atPrimeLeftOverlapComparison R q x y g) (c ⊗ₜ[Localization.Away x] v))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact atPrimeLeftOverlapComparison_tmul R q x y g c v

theorem atPrimeNativeOverlapTransition_right :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayRightAlgebra x y
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
      (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
    ∀ (c : Localization.Away (x*y)) (v : Γ(D,g ⁻¹ᵁ pairRightAffine A x y)),
      atPrimeLeftOverlapComparison R q x y g
        ((atPrimeNativeOverlapTransition R q x y g).symm
          (c ⊗ₜ[Localization.Away y] v)) =
        c • (show Γ(D,g ⁻¹ᵁ pairOverlapAffine A x y) from (D.presheaf.map (homOfLE (g.preimage_mono
          ((pairOpen A x y).ι.preimage_mono
            ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right)))).op).hom v) := by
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
  intro c v
  change (atPrimeLeftOverlapComparison R q x y g)
    ((atPrimeLeftOverlapComparison R q x y g).symm
      ((atPrimeRightOverlapComparison R q x y g) (c ⊗ₜ[Localization.Away y] v))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact atPrimeRightOverlapComparison_tmul R q x y g c v
end VasiuICM
#print axioms VasiuICM.atPrimeNativeOverlapTransition_left
#print axioms VasiuICM.atPrimeNativeOverlapTransition_right
