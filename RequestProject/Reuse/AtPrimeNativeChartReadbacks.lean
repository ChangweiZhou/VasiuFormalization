import RequestProject.Reuse.AtPrimeNativeChartValues
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y a : Localization.AtPrime q)

theorem atPrimeLeftChartValue_algebraMap :
    atPrimeLeftChartValue R q x y (algebraMap _ (Localization.Away x) a) =
      (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι.app
        (PrimeSpectrum.basicOpen x)
        (((Scheme.ΓSpecIso (CommRingCat.of (Localization.AtPrime q))).inv ≫
          (Spec (CommRingCat.of (Localization.AtPrime q))).presheaf.map
            (homOfLE (show PrimeSpectrum.basicOpen x ≤ ⊤ from le_top)).op).hom a) := by
  have hraw := raw_chartSourceValue_image R q x a _
    (pairLeftChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)
  have hnative := nativeOpenBasicChartEquiv_algebraMap
    (CommRingCat.of (Localization.AtPrime q))
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) x le_sup_left a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hraw.trans hnative

theorem atPrimeRightChartValue_algebraMap :
    atPrimeRightChartValue R q x y (algebraMap _ (Localization.Away y) a) =
      (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι.app
        (PrimeSpectrum.basicOpen y)
        (((Scheme.ΓSpecIso (CommRingCat.of (Localization.AtPrime q))).inv ≫
          (Spec (CommRingCat.of (Localization.AtPrime q))).presheaf.map
            (homOfLE (show PrimeSpectrum.basicOpen y ≤ ⊤ from le_top)).op).hom a) := by
  have hraw := raw_chartSourceValue_image R q y a _
    (pairRightChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)
  have hnative := nativeOpenBasicChartEquiv_algebraMap
    (CommRingCat.of (Localization.AtPrime q))
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) y le_sup_right a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hraw.trans hnative

end VasiuICM
#print axioms VasiuICM.atPrimeLeftChartValue_algebraMap
#print axioms VasiuICM.atPrimeRightChartValue_algebraMap
