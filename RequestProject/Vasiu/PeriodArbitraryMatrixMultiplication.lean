import RequestProject.Vasiu.PeriodArbitraryMatrixMarking
import RequestProject.Vasiu.WeierstrassCubicIntrinsicFieldTorsion
import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Literal right multiplication of arbitrary period marking columns.
This is actual point/section arithmetic, not an action defined by transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness
local instance arbitraryMatrixMultiplicationElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodLevelBasisChange_mul (N : ℕ)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N × ZMod N) :
    periodLevelBasisChange N (A*B) x = periodLevelBasisChange N A (periodLevelBasisChange N B x) := by
  simp only [periodLevelBasisChange_apply]
  change (((A.val*B.val) 0 0)*x.1+((A.val*B.val) 0 1)*x.2,
    ((A.val*B.val) 1 0)*x.1+((A.val*B.val) 1 1)*x.2) = _
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  apply Prod.ext <;> dsimp <;> ring

 theorem periodLevelMatrixPoint_mul (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N × ZMod N) :
    periodLevelMatrixPoint J N hN (A*B) x =
      periodLevelMatrixPoint J N hN A (periodLevelBasisChange N B x) := by
  change (periodLevelTorsionEquiv J N hN (periodLevelBasisChange N (A*B) x)).val = _
  rw [periodLevelBasisChange_mul]
  rfl

 theorem periodLevelMatrixPoint_linComb (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N × ZMod N) :
    periodLevelMatrixPoint J N hN A x =
      x.1.val • periodLevelMatrixPoint J N hN A (1,0) +
      x.2.val • periodLevelMatrixPoint J N hN A (0,1) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hx : x = x.1.val • (1,0) + x.2.val • (0,1) := by
    apply Prod.ext <;> simp [nsmul_eq_mul]
  have h := congrArg (fun y => (periodLevelMatrixTorsionEquiv J N hN A y).val) hx
  simpa only [map_add,map_nsmul,Submodule.coe_add,Submodule.coe_smul] using! h

 theorem periodLevelMatrixPoint_mul_first (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    periodLevelMatrixPoint J N hN (A*B) (1,0) =
      (B 0 0).val • periodLevelMatrixPoint J N hN A (1,0) +
      (B 1 0).val • periodLevelMatrixPoint J N hN A (0,1) := by
  rw [periodLevelMatrixPoint_mul,periodLevelMatrixPoint_linComb,periodLevelBasisChange_apply]
  simp only [mul_one,mul_zero,add_zero]

 theorem periodLevelMatrixPoint_mul_second (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    periodLevelMatrixPoint J N hN (A*B) (0,1) =
      (B 0 1).val • periodLevelMatrixPoint J N hN A (1,0) +
      (B 1 1).val • periodLevelMatrixPoint J N hN A (0,1) := by
  rw [periodLevelMatrixPoint_mul,periodLevelMatrixPoint_linComb,periodLevelBasisChange_apply]
  simp only [mul_one,mul_zero,zero_add]

 theorem awayPeriodLevelPoint_mul_first (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (N : ℕ) (hN : 0<N) (hNp : Nat.Coprime N p)
    (k u : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    awayPeriodLevelPoint p hp J N hN hNp (k*u) (1,0) =
      ((awayIntegralMatrixResidue p hp N (Nat.ne_of_gt hN) hNp u) 0 0).val •
        awayPeriodLevelPoint p hp J N hN hNp k (1,0) +
      ((awayIntegralMatrixResidue p hp N (Nat.ne_of_gt hN) hNp u) 1 0).val •
        awayPeriodLevelPoint p hp J N hN hNp k (0,1) := by
  unfold awayPeriodLevelPoint
  rw [map_mul]
  exact periodLevelMatrixPoint_mul_first J N hN _ _

 theorem awayPeriodLevelPoint_mul_second (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (N : ℕ) (hN : 0<N) (hNp : Nat.Coprime N p)
    (k u : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    awayPeriodLevelPoint p hp J N hN hNp (k*u) (0,1) =
      ((awayIntegralMatrixResidue p hp N (Nat.ne_of_gt hN) hNp u) 0 1).val •
        awayPeriodLevelPoint p hp J N hN hNp k (1,0) +
      ((awayIntegralMatrixResidue p hp N (Nat.ne_of_gt hN) hNp u) 1 1).val •
        awayPeriodLevelPoint p hp J N hN hNp k (0,1) := by
  unfold awayPeriodLevelPoint
  rw [map_mul]
  exact periodLevelMatrixPoint_mul_second J N hN _ _

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelMatrixPoint_mul_first
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodLevelPoint_mul_second
