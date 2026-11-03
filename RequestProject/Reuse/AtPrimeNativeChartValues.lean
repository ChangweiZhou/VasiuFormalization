import RequestProject.Reuse.RawChartSourceValue
import RequestProject.Reuse.PuncturedNativeCharts
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)

def atPrimeLeftChartValue : Localization.Away x ≃+*
    Γ(pairOpen (CommRingCat.of (Localization.AtPrime q)) x y,
      pairLeftAffine (CommRingCat.of (Localization.AtPrime q)) x y) :=
  raw_chartSourceValue R q x x _
    (pairLeftChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)

def atPrimeRightChartValue : Localization.Away y ≃+*
    Γ(pairOpen (CommRingCat.of (Localization.AtPrime q)) x y,
      pairRightAffine (CommRingCat.of (Localization.AtPrime q)) x y) :=
  raw_chartSourceValue R q y y _
    (pairRightChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)

theorem atPrimeLeftChartValue_heq : HEq
    (pairLeftChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)
    (atPrimeLeftChartValue R q x y) :=
  raw_chartSourceValue_heq R q x x _ _

theorem atPrimeRightChartValue_heq : HEq
    (pairRightChartEquiv (CommRingCat.of (Localization.AtPrime q)) x y)
    (atPrimeRightChartValue R q x y) :=
  raw_chartSourceValue_heq R q y y _ _
end VasiuICM
#print axioms VasiuICM.atPrimeLeftChartValue
#print axioms VasiuICM.atPrimeRightChartValue
#print axioms VasiuICM.atPrimeLeftChartValue_heq
#print axioms VasiuICM.atPrimeRightChartValue_heq
