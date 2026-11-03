import RequestProject.Reuse.AtPrimeNativeChartReadbacks
import RequestProject.Reuse.NativeChartIntersection
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y a : Localization.AtPrime q)

def atPrimeOverlapChartValue : Localization.Away (x*y) ≃+*
    Γ(pairOpen (CommRingCat.of (Localization.AtPrime q)) x y,
      pairOverlapAffine (CommRingCat.of (Localization.AtPrime q)) x y) :=
  raw_chartSourceValue R q (x*y) (x*y) _
    (pairOverlapChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)

theorem atPrimeOverlapChartValue_algebraMap :
    atPrimeOverlapChartValue R q x y (algebraMap _ (Localization.Away (x*y)) a) =
      (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).ι.app
        (PrimeSpectrum.basicOpen (x*y))
        (((Scheme.ΓSpecIso (CommRingCat.of (Localization.AtPrime q))).inv ≫
          (Spec (CommRingCat.of (Localization.AtPrime q))).presheaf.map
            (homOfLE (show PrimeSpectrum.basicOpen (x*y) ≤ ⊤ from le_top)).op).hom a) := by
  have hraw := raw_chartSourceValue_image R q (x*y) a _
    (pairOverlapChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)
  have hnative := nativeOpenBasicChartEquiv_algebraMap
    (CommRingCat.of (Localization.AtPrime q))
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) (x*y)
    ((PrimeSpectrum.basicOpen_mul x y).trans_le (inf_le_left.trans le_sup_left)) a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hraw.trans hnative
end VasiuICM
#print axioms VasiuICM.atPrimeOverlapChartValue
#print axioms VasiuICM.atPrimeOverlapChartValue_algebraMap
