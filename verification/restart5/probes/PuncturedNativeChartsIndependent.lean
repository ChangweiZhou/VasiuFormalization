import RequestProject.Reuse.PuncturedNativeCharts
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable (A : CommRingCat.{u}) (x y : A)
example : Localization.Away x ≃+* Γ(pairOpen A x y,pairLeftAffine A x y) := pairLeftChartEquiv A x y
example : Localization.Away y ≃+* Γ(pairOpen A x y,pairRightAffine A x y) := pairRightChartEquiv A x y
example [IsLocalRing A] (hm : IsLocalRing.maximalIdeal A = Ideal.span ({x,y} : Set A)) : (pairOpen A x y : Set (Spec A)) = {q | q ≠ IsLocalRing.closedPoint A} := pairOpen_eq_punctured A x y hm
end VasiuICM
#check VasiuICM.pairLeftChartEquiv
#print axioms VasiuICM.pairLeftChartEquiv
#check VasiuICM.pairRightChartEquiv
#print axioms VasiuICM.pairRightChartEquiv
#check VasiuICM.pairOpen_eq_punctured
#print axioms VasiuICM.pairOpen_eq_punctured
#check VasiuICM.pairLeftChart_app_readback
#print axioms VasiuICM.pairLeftChart_app_readback
#check VasiuICM.pairRightChart_app_readback
#print axioms VasiuICM.pairRightChart_app_readback
