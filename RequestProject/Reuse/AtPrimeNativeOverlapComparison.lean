import RequestProject.Reuse.AtPrimeOverlapChartSquares
import RequestProject.Reuse.NativeChartTensorComparison
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

def atPrimeLeftOverlapComparison :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayRightAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
      (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
    Localization.Away (x*y) ⊗[Localization.Away x] Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
      ≃ₗ[Localization.Away (x*y)] Γ(D,g ⁻¹ᵁ pairOverlapAffine A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := awayRightAlgebra x y
  haveI := doubleAwayRight_isLocalization x y
  exact nativeChartTensorComparison g (pairLeftAffine A x y) (pairOverlapAffine A x y)
    ((pairOpen A x y).ι.preimage_mono
      ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left))
    (Localization.Away x) (Localization.Away (x*y))
    (algebraMap (Localization.AtPrime q) (Localization.Away x) y)
    (atPrimeLeftChartValue R q x y) (atPrimeOverlapChartValue R q x y)
    (atPrimeLeftChartValue_overlap_basicOpen R q x y)
    (atPrimeLeftChartValue_overlap_square R q x y)

def atPrimeRightOverlapComparison :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
      (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
    Localization.Away (x*y) ⊗[Localization.Away y] Γ(D,g ⁻¹ᵁ pairRightAffine A x y)
      ≃ₗ[Localization.Away (x*y)] Γ(D,g ⁻¹ᵁ pairOverlapAffine A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := awayLeftAlgebra x y
  haveI := doubleAwayLeft_isLocalization x y
  exact nativeChartTensorComparison g (pairRightAffine A x y) (pairOverlapAffine A x y)
    ((pairOpen A x y).ι.preimage_mono
      ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right))
    (Localization.Away y) (Localization.Away (x*y))
    (algebraMap (Localization.AtPrime q) (Localization.Away y) x)
    (atPrimeRightChartValue R q x y) (atPrimeOverlapChartValue R q x y)
    (atPrimeRightChartValue_overlap_basicOpen R q x y)
    (atPrimeRightChartValue_overlap_square R q x y)
end VasiuICM
#print axioms VasiuICM.atPrimeLeftOverlapComparison
#print axioms VasiuICM.atPrimeRightOverlapComparison
