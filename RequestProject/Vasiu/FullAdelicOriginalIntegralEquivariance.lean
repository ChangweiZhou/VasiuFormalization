import RequestProject.Vasiu.FullAdelicOriginalPeriodPoint
import RequestProject.Vasiu.AwayPeriodOriginalIntegralEquivariance
import RequestProject.Vasiu.AwayIntegralMatrixLevelEquiv
import RequestProject.Vasiu.AwayIndependentRationalFullAction

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Arbitrary FULL integral right translation of the SAME canonical original
period point. Native action parameters are inverse represented restrictions;
this convention is not suppressed or replaced by a transported action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

/-- Native contravariant parameter for analytic RIGHT multiplication by u. -/
def fullIntegralRightNativeParameter (u : generalLinearTwoMatrixIntegralSubgroup) :
    generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp) :=
  (awayIntegralMatrixToLevel p hp (fullIntegralAwayMatrixRestriction p hp u))⁻¹

@[simp] theorem fullIntegralRightNativeParameter_inverse_matrix
    (u : generalLinearTwoMatrixIntegralSubgroup) :
    awayIntegralLevelMatrixHom p hp (fullIntegralRightNativeParameter p hp u)⁻¹ =
      fullIntegralAwayMatrixRestriction p hp u := by
  simp only [fullIntegralRightNativeParameter,inv_inv,awayIntegralMatrixToLevel_matrix]

theorem fullAdelicOriginalLimitPoint_integral
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (u : generalLinearTwoMatrixIntegralSubgroup) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      awayIndependentRationalIntegralLimitMap p hp (fullIntegralRightNativeParameter p hp u) =
    fullAdelicOriginalLimitPoint p hp h3p J (g*u.val) := by
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩
  let Jq := rationalConjugateHodgePoint
    ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J
  have hq : rationalMatrixToFiniteAdeles q*k.val = g := rationalAdelicLatticeLeftFactor_factorization g
  have hqu : rationalMatrixToFiniteAdeles q*(k*u).val = g*u.val := by
    change rationalMatrixToFiniteAdeles q*(k.val*u.val) = g*u.val
    rw [←mul_assoc,hq]
  rw [fullAdelicOriginalLimitPoint_of_factorization p hp h3p J g q k hq,
    fullAdelicOriginalLimitPoint_of_factorization p hp h3p J (g*u.val) q (k*u) hqu]
  change awayPeriodOriginalLimitPoint p hp h3p Jq (fullIntegralAwayMatrixRestriction p hp k) ≫
      awayIndependentRationalIntegralLimitMap p hp (fullIntegralRightNativeParameter p hp u) =
    awayPeriodOriginalLimitPoint p hp h3p Jq (fullIntegralAwayMatrixRestriction p hp (k*u))
  rw [awayPeriodOriginalLimitPoint_integral,fullIntegralRightNativeParameter_inverse_matrix,map_mul]

/-- In particular the full integral restriction kernel acts trivially.
This includes p-supported factors used to compare a full rational diagonal
with the genuine away embedding whose p-component is one. -/
theorem fullAdelicOriginalLimitPoint_restrictionKernel
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (u : generalLinearTwoMatrixIntegralSubgroup)
    (hu : fullIntegralAwayMatrixRestriction p hp u = 1) :
    fullAdelicOriginalLimitPoint p hp h3p J (g*u.val) =
      fullAdelicOriginalLimitPoint p hp h3p J g := by
  have hparam : fullIntegralRightNativeParameter p hp u = 1 := by
    unfold fullIntegralRightNativeParameter
    rw [hu]
    apply inv_eq_one.mpr
    apply awayIntegralLevelMatrixHom_injective p hp
    rw [awayIntegralMatrixToLevel_matrix,map_one]
  have h := fullAdelicOriginalLimitPoint_integral p hp h3p J g u
  simpa only [hparam,awayIndependentRationalIntegralLimitMap_one,Category.comp_id] using! h.symm

/-- Same theorem for the already-constructed full represented native action. -/
theorem fullAdelicOriginalLimitPoint_integral_fullAction (hp5 : 5 ≤ p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (u : generalLinearTwoMatrixIntegralSubgroup) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      (awayIndependentRationalFullRepresentedAction p hp hp5
        (fullIntegralRightNativeParameter p hp u).val).asIso.hom.left =
    fullAdelicOriginalLimitPoint p hp h3p J (g*u.val) := by
  rw [awayIndependentRationalFullRepresentedAction_integral]
  exact fullAdelicOriginalLimitPoint_integral p hp h3p J g u
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullIntegralRightNativeParameter_inverse_matrix
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_integral
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_integral_fullAction

#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_restrictionKernel
