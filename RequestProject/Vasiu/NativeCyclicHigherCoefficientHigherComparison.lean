import RequestProject.Vasiu.NativeCyclicHigherCoefficientMarkedComparison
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

theorem nativeCyclicHigherCoefficient_higherFirst :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (nativeCyclicHigherMarkedFirst V d N hd huS A' B' hb') =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b)
      (nativeCyclicHigherMarkedFirst W d N hd hu A B hb)) := by
  rw [nativeCyclicHigherFirst_as_image,nativeCyclicHigherFirst_as_image]
  exact nativeCyclicHigherCoefficientGroupIso_image W f V h d N hd hu A B A' B' hA hB hb hb' A A' hA

theorem nativeCyclicHigherCoefficient_higherSecond :
    (HS).groupObjectIsoSection ((H0).baseChange b) ec (𝟙 _)
      (nativeCyclicHigherMarkedSecond V d N hd huS A' B' hb') =
    (H0).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b)
      (nativeCyclicHigherMarkedSecond W d N hd hu A B hb)) := by
  rw [nativeCyclicHigherSecond_as_image,nativeCyclicHigherSecond_as_image]
  exact nativeCyclicHigherCoefficientGroupIso_image W f V h d N hd hu A B A' B' hA hB hb hb' _ _
    (cyclicCoefficientCurveEq_multiple W f V h d B B' hB)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherCoefficient_higherFirst
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherCoefficient_higherSecond
