import RequestProject.Reuse.AtPrimeNativeOverlapComparison
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

def atPrimeNativeOverlapTransition :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := awayRightAlgebra x y
    letI := awayLeftAlgebra x y
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    Localization.Away (x*y) ⊗[Localization.Away x] Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)
      ≃ₗ[Localization.Away (x*y)]
      Localization.Away (x*y) ⊗[Localization.Away y] Γ(D,g ⁻¹ᵁ pairRightAffine A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := awayRightAlgebra x y
  letI := awayLeftAlgebra x y
  letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
    (Localization.Away x) (atPrimeLeftChartValue R q x y)
  letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
    (Localization.Away y) (atPrimeRightChartValue R q x y)
  letI := nativeChartSectionAlgebra g (pairOverlapAffine A x y)
    (Localization.Away (x*y)) (atPrimeOverlapChartValue R q x y)
  exact (atPrimeLeftOverlapComparison R q x y g).trans
    (atPrimeRightOverlapComparison R q x y g).symm
end VasiuICM
#print axioms VasiuICM.atPrimeNativeOverlapTransition
