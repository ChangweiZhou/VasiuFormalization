import RequestProject.Vasiu.NativeCyclicHigherCoefficientImages
import RequestProject.Vasiu.NativeCyclicCoefficientCurveEqMultiples
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

/-! Actual marked-family comparison of higher cyclic quotients under arbitrary
coefficient/source-curve alignment. No marked target comparison is supplied. -/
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

local notation "F0" => nativeCyclicHigherMarkedFamily W d N hd hu A B hb
local notation "FS" => nativeCyclicHigherMarkedFamily V d N hd huS A' B' hb'
local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom f)
local notation "ec" => nativeCyclicHigherCoefficientGroupIso W f V h d N hd hu A B A' B' hA hB hb hb'

def nativeCyclicHigherCoefficientCarrierIso :
    (FS).family.carrier ≅ ((F0).baseChange f).family.carrier :=
  (HS).groupObjectIsoCarrier ((H0).baseChange b) ec

theorem nativeCyclicHigherCoefficient_markedFirst :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _) (FS).first =
      ((F0).baseChange f).first := by
  change (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _) (FS).first =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b) (F0).first)
  rw [nativeCyclicHigherMarkedFirst_as_image,nativeCyclicHigherMarkedFirst_as_image]
  exact nativeCyclicHigherCoefficientGroupIso_image W f V h d N hd hu A B A' B' hA hB hb hb' _ _
    (cyclicCoefficientCurveEq_multiple W f V h N A A' hA)

theorem nativeCyclicHigherCoefficient_markedSecond :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _) (FS).second =
      ((F0).baseChange f).second := by
  change (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _) (FS).second =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b) (F0).second)
  rw [nativeCyclicHigherMarkedSecond_as_image,nativeCyclicHigherMarkedSecond_as_image]
  exact nativeCyclicHigherCoefficientGroupIso_image W f V h d N hd hu A B A' B' hA hB hb hb' _ _
    (cyclicCoefficientCurveEq_multiple W f V h d _ _
      (cyclicCoefficientCurveEq_multiple W f V h N B B' hB))

theorem nativeCyclicHigherCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (FS).family ((F0).baseChange f).family
      (FS).first (FS).second ((F0).baseChange f).first ((F0).baseChange f).second
      (nativeCyclicHigherCoefficientCarrierIso W f V h d N hd hu A B A' B' hA hB hb hb') := by
  refine ⟨(HS).groupObjectIsoCarrier_over ((H0).baseChange b) ec,
    (HS).groupObjectIsoCarrier_origin ((H0).baseChange b) ec,?_,?_⟩
  · have he := congrArg Subtype.val
      (nativeCyclicHigherCoefficient_markedFirst W f V h d N hd hu A B A' B' hA hB hb hb')
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! he
  · have he := congrArg Subtype.val
      (nativeCyclicHigherCoefficient_markedSecond W f V h d N hd hu A B A' B' hA hB hb hb')
    simpa only [CommGroupSchemeOver.groupObjectIsoSection_val] using! he

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherCoefficientCarrierIso_spec
