import RequestProject.Vasiu.NativeCubicCyclicQuotientCurveIdentity
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientGroupSections
import RequestProject.Vasiu.NativeGroupObjectIsoSectionComposition

/-! Actual cyclic quotient coefficient comparison followed by equality of
the mapped source equation and its defining ordered kernel basis. The iso
is oriented from the native target over the new ring to the old quotient's
native base change. Every quotient-image section is retained. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f = V)
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hP : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f P) = P')
variable (hQ : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f Q) = Q')
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver n (𝟙 _) P' Q')

local notation "huS" => cyclicCoefficient_level_unit f n hu
local notation "PS" => cyclicCoefficientSection W f P
local notation "QS" => cyclicCoefficientSection W f Q
local notation "hbS" => cyclicCoefficientSection_basis W f P Q n hb
local notation "H0" => nativeCyclicQuotientCommGroup W n hu P Q hn hb
local notation "HC" => nativeCyclicQuotientCommGroup (W.map f) n huS PS QS hn hbS
local notation "HV" => nativeCyclicQuotientCommGroup V n huS P' Q' hn hb'
local notation "b" => Spec.map (CommRingCat.ofHom f)
local notation "ei" => nativeCyclicQuotientCurveIdentityGroupIso (W.map f) V h n huS PS QS P' Q' hP hQ hn hbS hb'
local notation "eb" => nativeCyclicQuotientCoefficientGroupIso W f n hu P Q hn hb

def nativeCyclicQuotientCoefficientCurveEqGroupIso :
    Grp.mk (HV).overObj ≅ Grp.mk ((H0).baseChange b).overObj :=
  (ei).symm ≪≫ eb

local notation "ec" => nativeCyclicQuotientCoefficientCurveEqGroupIso W f V h n hu P Q P' Q' hP hQ hn hb hb'

@[reassoc] theorem nativeCyclicQuotientCoefficientCurveEqGroupIso_over :
    ((HV).groupObjectIsoCarrier ((H0).baseChange b) ec).hom ≫
      ((H0).baseChange b).hom = (HV).hom :=
  (HV).groupObjectIsoCarrier_over ((H0).baseChange b) ec

theorem nativeCyclicQuotientCoefficientCurveEqGroupIso_origin :
    (HV).one ≫ ((HV).groupObjectIsoCarrier ((H0).baseChange b) ec).hom =
      ((H0).baseChange b).one :=
  (HV).groupObjectIsoCarrier_origin ((H0).baseChange b) ec

theorem nativeCyclicQuotientCoefficientCurveEqGroupIso_sectionImage
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (A' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
    (hA : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f A) = A') :
    (HV).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (nativeCyclicQuotientSectionImage V n huS P' Q' hn hb' A') =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b)
      (nativeCyclicQuotientSectionImage W n hu P Q hn hb A)) := by
  have hf : (HC).groupObjectIsoSection (HV) ei (𝟙 _)
      (nativeCyclicQuotientSectionImage (W.map f) n huS PS QS hn hbS
        (cyclicCoefficientSection W f A)) =
      nativeCyclicQuotientSectionImage V n huS P' Q' hn hb' A' := by
    rw [nativeCyclicQuotientCurveIdentityGroupIso_sectionImage, hA]
  have hi : (HV).groupObjectIsoSection (HC) (ei).symm (𝟙 _)
      (nativeCyclicQuotientSectionImage V n huS P' Q' hn hb' A') =
      nativeCyclicQuotientSectionImage (W.map f) n huS PS QS hn hbS
        (cyclicCoefficientSection W f A) := by
    rw [← hf]
    exact (HV).groupObjectIsoSection_inv_hom (HC) (ei).symm (𝟙 _) _
  change (HV).groupObjectIsoSection ((H0).baseChange b) ((ei).symm ≪≫ eb) (𝟙 _) _ = _
  rw [CommGroupSchemeOver.groupObjectIsoSection_trans, hi]
  exact nativeCyclicQuotientCoefficientGroupIso_sectionImage W f n hu P Q hn hb A

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCoefficientCurveEqGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCoefficientCurveEqGroupIso_over
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCoefficientCurveEqGroupIso_origin
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCoefficientCurveEqGroupIso_sectionImage
