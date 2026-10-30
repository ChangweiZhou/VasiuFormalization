import RequestProject.Vasiu.NativeCyclicCoefficientSectionMultiples
import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel

/-! Actual coefficient/source-curve alignment of a higher section produces
alignment of the nested cyclic kernel section. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f=V)
variable (N : ℕ)
variable (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (A' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hA : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f A)=A')

include hA in
theorem cyclicCoefficientCurveEq_nestedKernel :
    nativeCurveIdentitySectionEquiv (W.map f) V h
      (cyclicCoefficientSection W f (nativeCyclicHigherKernelFirst W N A)) =
      nativeCyclicHigherKernelFirst V N A' := by
  unfold nativeCyclicHigherKernelFirst
  rw [cyclicCoefficientSection_nsmul,cyclicCoefficientSection_nsmul,
    nativeCurveIdentitySectionEquiv_nsmul,nativeCurveIdentitySectionEquiv_nsmul,hA]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicCoefficientCurveEq_nestedKernel
