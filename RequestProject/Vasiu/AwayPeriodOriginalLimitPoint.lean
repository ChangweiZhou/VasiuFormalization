import RequestProject.Vasiu.AwayPeriodOriginalFinitePoint
import RequestProject.Vasiu.AwayIndependentRationalLimitReceiver

/-! Coherent actual ORIGINAL finite-stage period points for an arbitrary
integral away-adelic marking, and their genuine inverse-limit point. The
limit is built from its original universal property, not from a transported
action or a point-bijection assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
local instance awayPeriodLimitFamilyElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
variable (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

 def awayPeriodOriginalStagePoint (i : AwayRationalDrinfeldIndex p) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier) :=
  (exists_awayPeriodOriginalFinitePoint p hp h3p J k i.three_dvd i.coprime
    (awayIndependentRationalStage p i)).choose

 theorem awayPeriodOriginalStagePoint_spec (i : AwayRationalDrinfeldIndex p) :
    let M := awayPeriodOriginalMarkedFamily p hp h3p J k
    let U := affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (1,0))
    let V := affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k (0,1))
    awayPeriodOriginalStagePoint p hp h3p J k i ≫ (awayIndependentRationalStage p i).baseMap =
      Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom) ∧
    awayPeriodOriginalStagePoint p hp h3p J k i ≫ (awayIndependentRationalStage p i).first.val =
      (classifierProjectedSection ℚ M U).val ∧
    awayPeriodOriginalStagePoint p hp h3p J k i ≫ (awayIndependentRationalStage p i).second.val =
      (classifierProjectedSection ℚ M V).val :=
  (exists_awayPeriodOriginalFinitePoint p hp h3p J k i.three_dvd i.coprime
    (awayIndependentRationalStage p i)).choose_spec

 theorem awayPeriodOriginalStagePoint_compatible {i j : AwayRationalDrinfeldIndex p} (h : i ≤ j) :
    awayPeriodOriginalStagePoint p hp h3p J k j ≫ awayIndependentRationalTransition p h =
      awayPeriodOriginalStagePoint p hp h3p J k i := by
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k
  have hi : 0 < i.val := by have := i.two_le; omega
  have hj : 0 < j.val := by have := j.two_le; omega
  let Ui := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (1,0))
  let Vi := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (0,1))
  let Uj := affinePointToSection (model J) (awayPeriodLevelPoint p hp J j.val hj j.coprime k (1,0))
  let Vj := affinePointToSection (model J) (awayPeriodLevelPoint p hp J j.val hj j.coprime k (0,1))
  have he : (j.val/i.val)*i.val = j.val := Nat.div_mul_cancel h
  have hr : 0 < j.val/i.val := by
    by_contra hn
    have hz : j.val/i.val = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz,zero_mul] at he
    omega
  have hlow := awayPeriodLevelPoint_lower_of_mul_eq p hp J k i.val (j.val/i.val)
    j.val hi hr hj i.coprime j.coprime he
  have hfirst := hlow.1
  have hsecond := hlow.2
  have hU : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) Uj = Ui := by
    change (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) Uj = Ui
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model J)) hfirst
  have hV : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) Vj = Vi := by
    change (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) (j.val/i.val) Vj = Vi
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model J)) hsecond
  have hsi := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  have hsj := awayPeriodOriginalStagePoint_spec p hp h3p J k j
  exact classifierPrescribedPoint_transition ℚ M
    (show i.toRational.val ≤ j.toRational.val from h) i.three_dvd
    (awayIndependentRationalStage p i) (awayIndependentRationalStage p j)
    Ui Vi Uj Vj hU hV
    (awayPeriodOriginalStagePoint p hp h3p J k i) (awayPeriodOriginalStagePoint p hp h3p J k j)
    hsi.1 hsj.1 hsi.2.1 hsi.2.2 hsj.2.1 hsj.2.2

 def awayPeriodOriginalLimitPoint : Spec (CommRingCat.of ℂ) ⟶ awayIndependentRationalLimitScheme p :=
  awayIndependentRationalLimitLift p (awayPeriodOriginalStagePoint p hp h3p J k)
    (awayPeriodOriginalStagePoint_compatible p hp h3p J k)

@[reassoc] theorem awayPeriodOriginalLimitPoint_projection (i : AwayRationalDrinfeldIndex p) :
    awayPeriodOriginalLimitPoint p hp h3p J k ≫ awayIndependentRationalLimitProjection p i =
      awayPeriodOriginalStagePoint p hp h3p J k i :=
  awayIndependentRationalLimitLift_projection p _ _ i

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalStagePoint_compatible
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalLimitPoint_projection
