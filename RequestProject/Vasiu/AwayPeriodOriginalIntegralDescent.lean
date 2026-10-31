import RequestProject.Vasiu.PeriodNativeSimultaneousIntegralCovariance
import RequestProject.Vasiu.AwayPeriodOriginalLimitPoint
import RequestProject.Vasiu.AwayPeriodPositiveSourceNormalization
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

/-! Simultaneous integral descent on the actual ORIGINAL period points at
EVERY original finite stage and their genuine limit. It uses one actual native
isomorphism carrying all finite labels, not merely equal residual classifiers. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open WeierstrassCubic GeneralLinearTwoAwayFromPCompactness
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree OriginalMarkedFamily
local instance awayOriginalIntegralDescentElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
variable (z : IntegralMatrixGL2) (J : HodgeDomain)
variable (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

theorem awayPeriodOriginalStagePoint_simultaneous_integral (i : AwayRationalDrinfeldIndex p) :
    awayPeriodOriginalStagePoint p hp h3p (rationalConjugateHodgePoint (integralMatrixPoint z) J)
      (awayIntegralIntegerMatrix p hp z*k) i = awayPeriodOriginalStagePoint p hp h3p J k i := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  let l := awayIntegralIntegerMatrix p hp z*k
  let M := awayPeriodOriginalMarkedFamily p hp h3p K l
  let L := awayPeriodOriginalMarkedFamily p hp h3p J k
  obtain ⟨e,he,ho,hpoint⟩ := exists_simultaneousIntegralPeriodNativeIso z J
  have hread (N : ℕ) (hN : 0 < N) (hNp : Nat.Coprime N p) (x : ZMod N×ZMod N) :
      (affinePointToSection (model K) (awayPeriodLevelPoint p hp K N hN hNp l x)).val ≫ e.hom =
      (affinePointToSection (model J) (awayPeriodLevelPoint p hp J N hN hNp k x)).val := by
    dsimp only [l,awayPeriodLevelPoint]
    rw [map_mul,awayIntegralIntegerMatrix_residue]
    exact hpoint N hN _ x
  have hm : AbelianSchemeCore.OriginalMarkedCarrierComparison M.family L.family
      M.first M.second L.first L.second e := by
    refine ⟨he,ho,?_,?_⟩
    · exact hread 3 (by decide) h3p (1,0)
    · exact hread 3 (by decide) h3p (0,1)
  have hc : classifierAlgHom ℚ M=classifierAlgHom ℚ L :=
    (classifierAlgHom_eq_iff ℚ M L).2 ⟨e,hm⟩
  have hi : 0 < i.val := by have := i.two_le; omega
  let U := affinePointToSection (model K) (awayPeriodLevelPoint p hp K i.val hi i.coprime l (1,0))
  let V := affinePointToSection (model K) (awayPeriodLevelPoint p hp K i.val hi i.coprime l (0,1))
  let U' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (1,0))
  let V' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (0,1))
  have hP := classifierProjectedSection_markedIso ℚ M L e hm U U' (hread i.val hi i.coprime (1,0))
  have hQ := classifierProjectedSection_markedIso ℚ M L e hm V V' (hread i.val hi i.coprime (0,1))
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p K l i
  have ht := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  letI : Algebra (CoordinateRing ℚ) ℂ := (classifierAlgHom ℚ L).toRingHom.toAlgebra
  apply (awayIndependentRationalStage p i).points_ext
  · exact hs.1.trans (congrArg (fun a => Spec.map (CommRingCat.ofHom a.toRingHom)) hc)
  · exact ht.1
  · exact hs.2.1.trans (hP.trans ht.2.1.symm)
  · exact hs.2.2.trans (hQ.trans ht.2.2.symm)

theorem awayPeriodOriginalLimitPoint_simultaneous_integral :
    awayPeriodOriginalLimitPoint p hp h3p (rationalConjugateHodgePoint (integralMatrixPoint z) J)
      (awayIntegralIntegerMatrix p hp z*k) = awayPeriodOriginalLimitPoint p hp h3p J k := by
  apply awayIndependentRationalLimit_hom_ext p
  intro i
  rw [awayPeriodOriginalLimitPoint_projection,awayPeriodOriginalLimitPoint_projection]
  exact awayPeriodOriginalStagePoint_simultaneous_integral p hp h3p z J k i

 theorem awayPeriodOriginalLimitPoint_integral_transition
    (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (z : IntegralMatrixGL2) (J : HodgeDomain)
    (k l : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (h : k.val = Matrix.GeneralLinearGroup.map
      (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z * l.val) :
    awayPeriodOriginalLimitPoint p hp h3p
      (rationalConjugateHodgePoint (integralMatrixPoint z) J) k =
    awayPeriodOriginalLimitPoint p hp h3p J l := by
  have hk : k = awayIntegralIntegerMatrix p hp z * l := by
    apply Subtype.ext
    change k.val = (awayIntegralIntegerMatrix p hp z).val * l.val
    rw [awayIntegralIntegerMatrix_val]
    exact h
  rw [hk]
  exact awayPeriodOriginalLimitPoint_simultaneous_integral p hp h3p z J l


end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalStagePoint_simultaneous_integral
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalLimitPoint_simultaneous_integral

#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalLimitPoint_integral_transition
