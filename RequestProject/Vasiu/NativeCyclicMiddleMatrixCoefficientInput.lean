import RequestProject.Vasiu.NativeCyclicHigherCoefficientHigherComparison
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput
import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChange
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
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hA : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f A)=A')
variable (hB : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f B)=B')
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')

local notation "huS" => cyclicCoefficient_level_unit f (e*(3*(d*N))) hu

local notation "F0" => nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb
local notation "FS" => nativeCyclicHigherMarkedFamily V e (d*N) he huS A' B' hb'
local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom f)
local notation "ec" => nativeCyclicHigherCoefficientGroupIso W f V h e (d*N) he hu A B A' B' hA hB hb hb'

variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "C3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)) C
local notation "MC" => cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C
local notation "MS" => cyclicMiddleMatrixMarkedSource V e d N he huS A' B' hb' C
local notation "c" => nativeCyclicHigherCoefficientCarrierIso W f V h e (d*N) he hu A B A' B' hA hB hb hb'

def cyclicMiddleMatrixCoefficientCarrierIso : (MS).family.carrier ≅ ((MC).baseChange f).family.carrier :=
  OriginalMarkedFamily.matrixBaseChangeIso F0 FS f c C3

theorem cyclicMiddleMatrixCoefficientCarrierIso_spec :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (MS).family ((MC).baseChange f).family
      (MS).first (MS).second ((MC).baseChange f).first ((MC).baseChange f).second
      (cyclicMiddleMatrixCoefficientCarrierIso W f V h e d N he hu A B A' B' hA hB hb hb' C) :=
  OriginalMarkedFamily.markedComparison_matrixBaseChange F0 FS f c
    (nativeCyclicHigherCoefficientCarrierIso_spec W f V h e (d*N) he hu A B A' B' hA hB hb hb') C3

theorem cyclicMiddleMatrixCoefficient_higherFirst :
    (cyclicMiddleMatrixFirst V e d N he huS A' B' hb' C).val ≫
      (cyclicMiddleMatrixCoefficientCarrierIso W f V h e d N he hu A B A' B' hA hB hb hb' C).hom =
    ((MC).family.localMarkedLiftSection b (cyclicMiddleMatrixFirst W e d N he hu A B hb C)).val := by
  have h1 := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherFirst W f V h e (d*N) he hu A B A' B' hA hB hb hb')
  have h2 := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherSecond W f V h e (d*N) he hu A B A' B' hA hB hb hb')
  simp only [CommGroupSchemeOver.groupObjectIsoSection_val] at h1 h2
  have hc := nativeCyclicHigherCoefficientCarrierIso_spec W f V h e (d*N) he hu A B A' B' hA hB hb hb'
  have hh := (FS).family.pointedMorphism_linComb ((F0).baseChange f).family.toCommGroupSchemeOver
    (c).hom hc.1 hc.2.1
    (nativeCyclicHigherMarkedFirst V e (d*N) he huS A' B' hb')
    (nativeCyclicHigherMarkedSecond V e (d*N) he huS A' B' hb') _ _ h1 h2
    (C.val 0 0).val (C.val 1 0).val
  change ((FS).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
    (nativeCyclicHigherMarkedFirst V e (d*N) he huS A' B' hb')
    (nativeCyclicHigherMarkedSecond V e (d*N) he huS A' B' hb')
    (C.val 0 0).val (C.val 1 0).val).val ≫ (c).hom =
    ((F0).family.localMarkedLiftSection b
      ((F0).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
        (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)
        (C.val 0 0).val (C.val 1 0).val)).val
  rw [(F0).family.localMarkedLiftSection_linComb]
  exact hh

theorem cyclicMiddleMatrixCoefficient_higherSecond :
    (cyclicMiddleMatrixSecond V e d N he huS A' B' hb' C).val ≫
      (cyclicMiddleMatrixCoefficientCarrierIso W f V h e d N he hu A B A' B' hA hB hb hb' C).hom =
    ((MC).family.localMarkedLiftSection b (cyclicMiddleMatrixSecond W e d N he hu A B hb C)).val := by
  have h1 := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherFirst W f V h e (d*N) he hu A B A' B' hA hB hb hb')
  have h2 := congrArg Subtype.val (nativeCyclicHigherCoefficient_higherSecond W f V h e (d*N) he hu A B A' B' hA hB hb hb')
  simp only [CommGroupSchemeOver.groupObjectIsoSection_val] at h1 h2
  have hc := nativeCyclicHigherCoefficientCarrierIso_spec W f V h e (d*N) he hu A B A' B' hA hB hb hb'
  have hh := (FS).family.pointedMorphism_linComb ((F0).baseChange f).family.toCommGroupSchemeOver
    (c).hom hc.1 hc.2.1
    (nativeCyclicHigherMarkedFirst V e (d*N) he huS A' B' hb')
    (nativeCyclicHigherMarkedSecond V e (d*N) he huS A' B' hb') _ _ h1 h2
    (C.val 0 1).val (C.val 1 1).val
  change ((FS).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
    (nativeCyclicHigherMarkedFirst V e (d*N) he huS A' B' hb')
    (nativeCyclicHigherMarkedSecond V e (d*N) he huS A' B' hb')
    (C.val 0 1).val (C.val 1 1).val).val ≫ (c).hom =
    ((F0).family.localMarkedLiftSection b
      ((F0).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (nativeCyclicHigherMarkedFirst W e (d*N) he hu A B hb)
        (nativeCyclicHigherMarkedSecond W e (d*N) he hu A B hb)
        (C.val 0 1).val (C.val 1 1).val)).val
  rw [(F0).family.localMarkedLiftSection_linComb]
  exact hh

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficientCarrierIso_spec
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficient_higherFirst
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficient_higherSecond
