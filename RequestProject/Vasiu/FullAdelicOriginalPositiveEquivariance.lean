import RequestProject.Vasiu.FullAdelicOriginalPeriodPoint
import RequestProject.Vasiu.FullPositiveNormalizationLift
import RequestProject.Vasiu.AwayPeriodOriginalPositiveStage
import RequestProject.Vasiu.PositiveDiagonalRightTranslationConvention
import RequestProject.Vasiu.AwayIndependentRationalPositiveGenerator

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Positive-degree equivariance of the SAME canonical original period point
at every full finite-adelic representative. The finite normalizing matrix may
vary with the stage; genuine full-integral factorization independence identifies
every resulting target with the same canonical full point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

private theorem fullOriginalPositive_conjugate_mul (q r : RationalGL2) (J : HodgeDomain) :
    rationalConjugateHodgePoint (q*r) J =
      rationalConjugateHodgePoint q (rationalConjugateHodgePoint r J) := by
  apply Subtype.ext
  simp only [rationalConjugateHodgePoint,map_mul,mul_inv_rev,mul_assoc]

private theorem fullOriginalPositive_normalizedHodge
    (q : RationalMatrixGL2) (z : IntegralMatrixGL2) (J : HodgeDomain)
    (d : ℕ) (hd : 0 < d) :
    rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
        (q*(integralMatrixToRationals z*positiveRationalDiagonalUnit d hd)))⁻¹ J =
    positiveDiagonalPeriodHodge
      (rationalConjugateHodgePoint (integralMatrixPoint z⁻¹)
        (rationalConjugateHodgePoint
          ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)) d hd := by
  simp only [map_mul,mul_inv_rev,fullOriginalPositive_conjugate_mul]
  have hz : ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
      (integralMatrixToRationals z))⁻¹ = integralMatrixPoint z⁻¹ := by
    change _ = (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
      (integralMatrixToRationals z⁻¹)
    rw [map_inv,map_inv]
  rw [hz]
  exact positiveDiagonalRationalPoint_inverse_hodge _ d hd

/-- Arbitrary full representative; the right multiplier is D_d, matching
native contravariant action parameter D_d⁻¹. -/
theorem fullAdelicOriginalLimitPoint_cyclic
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (d : ℕ) (hd : 0 < d) (hd2 : 2 ≤ d) (hdp : Nat.Coprime d p) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      awayIndependentRationalCyclicLimitMap p d hd2 hdp =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) := by
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩
  let Jq := rationalConjugateHodgePoint
    ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J
  have hq : rationalMatrixToFiniteAdeles q*k.val = g := rationalAdelicLatticeLeftFactor_factorization g
  apply awayIndependentRationalLimit_hom_ext p
  intro i
  obtain ⟨E,k',hfac,hstage⟩ := exists_awayPeriodOriginalPositiveStage p hp h3p Jq
    d hd hd2 hdp (fullIntegralAwayMatrixRestriction p hp k) i
  let z : IntegralMatrixGL2 := Matrix.SpecialLinearGroup.toGL E
  have hlift : (fullIntegralAwayMatrixRestriction p hp k).val *
      Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
        (positiveRationalDiagonalUnit d hd) =
    (awayIntegralIntegerMatrix p hp z).val *
      Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
        (positiveRationalDiagonalUnit d hd) * k'.val := by
    simpa only [awayIntegralIntegerMatrix_val,z] using! hfac
  obtain ⟨l,hl,hlfac⟩ := exists_fullPositiveNormalizationLift p hp d hd hdp z k k' hlift
  let r := q*(integralMatrixToRationals z*positiveRationalDiagonalUnit d hd)
  have hr : rationalMatrixToFiniteAdeles r*l.val =
      g*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd) := by
    calc
      _ = rationalMatrixToFiniteAdeles q *
          (rationalMatrixToFiniteAdeles (integralMatrixToRationals z) *
            rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd) * l.val) := by
        simp only [r,map_mul,mul_assoc]
      _ = rationalMatrixToFiniteAdeles q *
          (k.val*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) := by rw [←hlfac]
      _ = _ := by rw [←mul_assoc,hq]
  rw [Category.assoc,awayIndependentRationalCyclicLimitMap_projection,←Category.assoc,
    fullAdelicOriginalLimitPoint_of_factorization p hp h3p J g q k hq,
    awayPeriodOriginalLimitPoint_projection]
  rw [fullAdelicOriginalLimitPoint_of_factorization p hp h3p J
    (g*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) r l hr,
    awayPeriodOriginalLimitPoint_projection,hl]
  rw [show rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm r)⁻¹ J =
      positiveDiagonalPeriodHodge (rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) Jq) d hd from
        fullOriginalPositive_normalizedHodge q z J d hd]
  exact hstage

/-- Degree one included without any quotient construction at degree one. -/
theorem fullAdelicOriginalLimitPoint_positive
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (d : ℕ) (hd : 0 < d) (hdp : Nat.Coprime d p) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      (awayIndependentRationalPositiveLimitIso p d hd hdp).hom =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*rationalMatrixToFiniteAdeles (positiveRationalDiagonalUnit d hd)) := by
  by_cases h : d = 1
  · subst d
    have hD : positiveRationalDiagonalUnit 1 hd = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [positiveRationalDiagonalUnit,weightedDiagonalTwo]
    simp only [awayIndependentRationalPositiveLimitIso,dite_true,Iso.refl_hom,
      Category.comp_id,hD,map_one,mul_one]
  · have htwo : 2 ≤ d := by omega
    simp only [awayIndependentRationalPositiveLimitIso,h,dite_false,
      awayIndependentRationalCyclicLimitIso_hom]
    exact fullAdelicOriginalLimitPoint_cyclic p hp h3p J g d hd htwo hdp
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_cyclic
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_positive
