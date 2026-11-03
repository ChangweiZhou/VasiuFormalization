import RequestProject.Reuse.AtPrimeNativeChartReadbacks
import RequestProject.Reuse.NativeChartTensorComparison
import RequestProject.Reuse.NativeSpecSectionScalars
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)

theorem atPrimeNativeLeftKernel_action :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
      (Localization.Away x) (atPrimeLeftChartValue R q x y)
    ∀ (a : Localization.AtPrime q) (s : Γ(D,g ⁻¹ᵁ pairLeftAffine A x y)),
      (algebraMap (Localization.AtPrime q) (Localization.Away x) a) • s =
      nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι)
        (g ⁻¹ᵁ pairLeftAffine A x y) a * s := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := nativeChartSectionAlgebra g (pairLeftAffine A x y)
    (Localization.Away x) (atPrimeLeftChartValue R q x y)
  dsimp only
  intro a s
  have hr := congrArg (fun b => (g.app (pairLeftAffine A x y)).hom b)
    (atPrimeLeftChartValue_algebraMap R q x y a)
  have hn := nativeSpecSectionMap_preimage A (g ≫ (pairOpen A x y).ι)
    (PrimeSpectrum.basicOpen x) a
  change (g.app (pairLeftAffine A x y)).hom
    (atPrimeLeftChartValue R q x y (algebraMap _ (Localization.Away x) a)) * s = _
  exact congrArg (fun b => b * s) (hr.trans hn.symm)

theorem atPrimeNativeRightKernel_action :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
      (Localization.Away y) (atPrimeRightChartValue R q x y)
    ∀ (a : Localization.AtPrime q) (s : Γ(D,g ⁻¹ᵁ pairRightAffine A x y)),
      (algebraMap (Localization.AtPrime q) (Localization.Away y) a) • s =
      nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι)
        (g ⁻¹ᵁ pairRightAffine A x y) a * s := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := nativeChartSectionAlgebra g (pairRightAffine A x y)
    (Localization.Away y) (atPrimeRightChartValue R q x y)
  dsimp only
  intro a s
  have hr := congrArg (fun b => (g.app (pairRightAffine A x y)).hom b)
    (atPrimeRightChartValue_algebraMap R q x y a)
  have hn := nativeSpecSectionMap_preimage A (g ≫ (pairOpen A x y).ι)
    (PrimeSpectrum.basicOpen y) a
  change (g.app (pairRightAffine A x y)).hom
    (atPrimeRightChartValue R q x y (algebraMap _ (Localization.Away y) a)) * s = _
  exact congrArg (fun b => b * s) (hr.trans hn.symm)
end VasiuICM
#print axioms VasiuICM.atPrimeNativeLeftKernel_action
#print axioms VasiuICM.atPrimeNativeRightKernel_action
