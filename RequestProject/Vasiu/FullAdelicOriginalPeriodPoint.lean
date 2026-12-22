import RequestProject.Vasiu.FullIntegralAwayMatrixRestriction
import RequestProject.Vasiu.AwayPeriodOriginalIntegralDescent
import RequestProject.Vasiu.StandardModularAdelicPeriodComparison

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual original limit period points for arbitrary FULL finite-adelic
representatives. Independence uses the genuine GL2(Z) full-integral overlap
and original finite-stage uniqueness. It does NOT apply that intersection
claim to GL2(Z[1/p]) away-only overlaps, nor define an action by transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

private theorem originalPeriodRationalConjugate_mul (q r : RationalGL2) (J : HodgeDomain) :
    rationalConjugateHodgePoint (q*r) J = rationalConjugateHodgePoint q (rationalConjugateHodgePoint r J) := by
  apply Subtype.ext
  simp only [rationalConjugateHodgePoint,map_mul,mul_inv_rev,mul_assoc]

 theorem originalLimitPeriodPoint_factorization_independent
    (q r : RationalMatrixGL2) (k l : generalLinearTwoMatrixIntegralSubgroup) (J : HodgeDomain)
    (h : rationalMatrixToFiniteAdeles q*k.val=rationalMatrixToFiniteAdeles r*l.val) :
    awayPeriodOriginalLimitPoint p hp h3p
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)
      (fullIntegralAwayMatrixRestriction p hp k) =
    awayPeriodOriginalLimitPoint p hp h3p
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm r)⁻¹ J)
      (fullIntegralAwayMatrixRestriction p hp l) := by
  obtain ⟨z,hz,hkl⟩ := exists_integral_factorization_transition q r k.val l.val k.property l.property h
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (A:=ℚ)
  have hrat : integralMatrixPoint z*(e.symm r)⁻¹=(e.symm q)⁻¹ := by
    change e.symm (integralMatrixToRationals z)*(e.symm r)⁻¹=(e.symm q)⁻¹
    rw [hz,map_mul,map_inv]
    group
  have hJ : rationalConjugateHodgePoint (integralMatrixPoint z)
      (rationalConjugateHodgePoint (e.symm r)⁻¹ J) =
      rationalConjugateHodgePoint (e.symm q)⁻¹ J := by
    rw [← originalPeriodRationalConjugate_mul,hrat]
  have hk := fullIntegralAwayMatrixRestriction_integer_transition p hp z k l hkl
  rw [← hJ,hk]
  exact awayPeriodOriginalLimitPoint_simultaneous_integral p hp h3p z _ _

 def fullAdelicOriginalLimitPoint (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    Spec (CommRingCat.of ℂ) ⟶ awayIndependentRationalLimitScheme p :=
  awayPeriodOriginalLimitPoint p hp h3p
    (rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
        (rationalAdelicLatticeBasisChange g))⁻¹ J)
    (fullIntegralAwayMatrixRestriction p hp
      ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩)

 theorem fullAdelicOriginalLimitPoint_of_factorization (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2) (k : generalLinearTwoMatrixIntegralSubgroup)
    (h : rationalMatrixToFiniteAdeles q*k.val=g) :
    fullAdelicOriginalLimitPoint p hp h3p J g =
      awayPeriodOriginalLimitPoint p hp h3p
        (rationalConjugateHodgePoint
          ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)
        (fullIntegralAwayMatrixRestriction p hp k) := by
  apply originalLimitPeriodPoint_factorization_independent p hp h3p
  exact (rationalAdelicLatticeLeftFactor_factorization g).trans h.symm

 theorem fullAdelicOriginalLimitPoint_rational_left (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2) :
    fullAdelicOriginalLimitPoint p hp h3p
      (rationalConjugateHodgePoint ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q) J)
      (rationalMatrixToFiniteAdeles q*g) = fullAdelicOriginalLimitPoint p hp h3p J g := by
  let r := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩
  have hf : rationalMatrixToFiniteAdeles (q*r)*k.val=rationalMatrixToFiniteAdeles q*g := by
    rw [map_mul,mul_assoc]
    exact congrArg (rationalMatrixToFiniteAdeles q * ·) (rationalAdelicLatticeLeftFactor_factorization g)
  rw [fullAdelicOriginalLimitPoint_of_factorization p hp h3p _ _ (q*r) k hf]
  change awayPeriodOriginalLimitPoint p hp h3p _ (fullIntegralAwayMatrixRestriction p hp k) =
    awayPeriodOriginalLimitPoint p hp h3p _ (fullIntegralAwayMatrixRestriction p hp k)
  apply congrArg (fun J => awayPeriodOriginalLimitPoint p hp h3p J (fullIntegralAwayMatrixRestriction p hp k))
  apply Subtype.ext
  simp only [map_mul,mul_inv_rev,map_inv,rationalConjugateHodgePoint]
  group
  rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.originalLimitPeriodPoint_factorization_independent
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_of_factorization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_rational_left
