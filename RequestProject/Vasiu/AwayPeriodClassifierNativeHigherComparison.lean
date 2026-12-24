import RequestProject.Vasiu.ClassifierNativeSourceIsoCarrier
import RequestProject.Vasiu.AwayPeriodOriginalFinitePoint
import RequestProject.Vasiu.PeriodNativeFiniteMarkedSourceComparison
import RequestProject.Vasiu.OriginalClassifierNativeHigherFamily
import RequestProject.Vasiu.NativeCyclicHigherSourceIsoLabels

/-! Actual source bridge from the ORIGINAL classifier-native higher quotient
to the SAME period model's higher quotient. The source group isomorphism is
constructed from the existing original classifier, not supplied as a premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness OriginalMarkedFamily
local instance awayClassifierHigherElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
variable (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 0 < d) (hN : 0 < N) (hd2 : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N):ℕ):ℂ)) (hprod : Nat.Coprime (d*(3*N)) p)
local notation "M" => awayPeriodOriginalMarkedFamily p hp h3p J k
local notation "C" => awayIntegralMatrixResidue p hp (d*(3*N))
  (Nat.ne_of_gt (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))) hprod k
local notation "U" => periodMatrixHigherFirst J d N hd hN C
local notation "V" => periodMatrixHigherSecond J d N hd hN C
local notation "hb" => periodMatrixHigherBasis J d N hd hN C
local notation "W" => classifierNativeCurve ℚ M
local notation "UN" => classifierNativeSection ℚ M U
local notation "VN" => classifierNativeSection ℚ M V
local notation "hbN" => classifierNativeHigher_basis ℚ M d N U V hb
local notation "FT" => classifierNativeHigherFamily ℚ M d N hd2 hu U V hb
local notation "FJ" => periodMatrixHigherFamily J d N hd hN hd2 hu C

/-- The statement below with both families written as `nativeCyclicHigherMarkedFamily` (Dec 2
Mathlib: rewriting with the group-isomorphism lemma is fast only when the families appear in
this form; `classifierNativeHigherFamily` and `periodMatrixHigherFamily` unfold to them). -/
private theorem exists_awayPeriodClassifierNativeHigherComparison_native :
    ∃ T : Grp.mk (nativeCyclicHigherMarkedFamily W d N hd2 hu UN VN hbN).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (nativeCyclicHigherMarkedFamily (model J) d N hd2 hu U V hb).family.toCommGroupSchemeOver.overObj,
      (nativeCyclicHigherMarkedFirst W d N hd2 hu UN VN hbN).val ≫ T.hom.hom.hom.left =
        (nativeCyclicHigherMarkedFirst (model J) d N hd2 hu U V hb).val ∧
      (nativeCyclicHigherMarkedSecond W d N hd2 hu UN VN hbN).val ≫ T.hom.hom.hom.left =
        (nativeCyclicHigherMarkedSecond (model J) d N hd2 hu U V hb).val ∧
      (nativeCyclicHigherMarkedFamily W d N hd2 hu UN VN hbN).first.val ≫ T.hom.hom.hom.left=(nativeCyclicHigherMarkedFamily (model J) d N hd2 hu U V hb).first.val ∧
      (nativeCyclicHigherMarkedFamily W d N hd2 hu UN VN hbN).second.val ≫ T.hom.hom.hom.left=(nativeCyclicHigherMarkedFamily (model J) d N hd2 hu U V hb).second.val := by
  -- Dec 2 Mathlib: keep `E` opaque (a `let` lets the kernel see its value's own type, which
  -- names the original marked family, wherever `E` is used).
  obtain ⟨E, hEdef⟩ : ∃ E : Grp.mk (projectiveCommGroupScheme W).overObj ≅
      Grp.mk (projectiveCommGroupScheme (model J)).overObj, E = (classifierNativeGroupIso ℚ M).symm :=
    ⟨_, rfl⟩
  have hE : E.hom.hom.hom.left=(classifierNativeIso ℚ M).inv := by
    rw [hEdef]
    exact classifierNativeGroupIso_inv_left ℚ M
  have hU : schemeHomOverToOverHom UN ≫ E.hom.hom.hom=schemeHomOverToOverHom U := by
    apply Over.OverMorphism.ext
    change ((U).val ≫ (classifierNativeIso ℚ M).hom) ≫ E.hom.hom.hom.left=(U).val
    rw [hE,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hV : schemeHomOverToOverHom VN ≫ E.hom.hom.hom=schemeHomOverToOverHom V := by
    apply Over.OverMorphism.ext
    change ((V).val ≫ (classifierNativeIso ℚ M).hom) ≫ E.hom.hom.hom.left=(V).val
    rw [hE,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let T := nativeCyclicHigherSourceGroupIso W (model J) d N hd2 hu UN VN U V hbN hb E hU
  refine ⟨T,?_,?_,?_,?_⟩
  · dsimp only [T]
    rw [nativeCyclicHigherSourceGroupIso_hom_left W (model J) d N hd2 hu UN VN U V hbN hb E hU]
    exact nativeCyclicHigherSourceIso_higher_first W (model J) d N hd2 hu UN VN U V hbN hb E hU
  · dsimp only [T]
    rw [nativeCyclicHigherSourceGroupIso_hom_left W (model J) d N hd2 hu UN VN U V hbN hb E hU]
    exact nativeCyclicHigherSourceIso_higher_second W (model J) d N hd2 hu UN VN U V hbN hb E hU hV
  · dsimp only [T]
    rw [nativeCyclicHigherSourceGroupIso_hom_left W (model J) d N hd2 hu UN VN U V hbN hb E hU]
    exact nativeCyclicHigherSourceIso_marked_first W (model J) d N hd2 hu UN VN U V hbN hb E hU
  · dsimp only [T]
    rw [nativeCyclicHigherSourceGroupIso_hom_left W (model J) d N hd2 hu UN VN U V hbN hb E hU]
    exact nativeCyclicHigherSourceIso_marked_second W (model J) d N hd2 hu UN VN U V hbN hb E hU hV


 theorem exists_awayPeriodClassifierNativeHigherComparison :
    ∃ T : Grp.mk (FT).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (FJ).family.toCommGroupSchemeOver.overObj,
      (nativeCyclicHigherMarkedFirst W d N hd2 hu UN VN hbN).val ≫ T.hom.hom.hom.left =
        (nativeCyclicHigherMarkedFirst (model J) d N hd2 hu U V hb).val ∧
      (nativeCyclicHigherMarkedSecond W d N hd2 hu UN VN hbN).val ≫ T.hom.hom.hom.left =
        (nativeCyclicHigherMarkedSecond (model J) d N hd2 hu U V hb).val ∧
      (FT).first.val ≫ T.hom.hom.hom.left=(FJ).first.val ∧
      (FT).second.val ≫ T.hom.hom.hom.left=(FJ).second.val :=
  exists_awayPeriodClassifierNativeHigherComparison_native p hp h3p J k d N hd hN hd2 hu hprod

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_awayPeriodClassifierNativeHigherComparison
