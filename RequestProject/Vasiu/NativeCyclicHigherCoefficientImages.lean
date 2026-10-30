import RequestProject.Vasiu.NativeCyclicHigherCoefficientGroupIso
import RequestProject.Vasiu.NativeCyclicHigherImageSections

/-! Every actual higher quotient image is retained by the arbitrary
coefficient/curve-alignment comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f=V)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hA : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f A)=A')
variable (hB : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f B)=B')
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A' B')

local notation "huS" => cyclicCoefficient_level_unit f (d*(3*N)) hu

local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (nativeCyclicHigherMarkedFamily W d N hd hu A B hb))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (nativeCyclicHigherMarkedFamily V d N hd huS A' B' hb'))
local notation "b" => Spec.map (CommRingCat.ofHom f)
local notation "ec" => nativeCyclicHigherCoefficientGroupIso W f V h d N hd hu A B A' B' hA hB hb hb'

theorem nativeCyclicHigherCoefficientGroupIso_image
    (C : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (C' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
    (hC : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f C)=C') :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (nativeCyclicHigherImage V d N hd huS A' B' hb' C') =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b)
      (nativeCyclicHigherImage W d N hd hu A B hb C)) :=
  nativeCyclicQuotientCoefficientCurveEqGroupIso_sectionImage W f V h d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B)
    (nativeCyclicHigherKernelFirst V N A') (nativeCyclicHigherKernelSecond V N B')
    (cyclicCoefficientCurveEq_nestedKernel W f V h N A A' hA)
    (cyclicCoefficientCurveEq_nestedKernel W f V h N B B' hB) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb)
    (nativeCyclicHigherKernel_basis V d N hd huS A' B' hb') C C' hC

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherCoefficientGroupIso_image
