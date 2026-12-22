import RequestProject.Vasiu.PeriodArbitraryLevelTorsion
import RequestProject.Vasiu.AwayIntegralMatrixResidue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Pi

/-! Arbitrary integral adelic markings through their ACTUAL compatible finite
residue matrices, on every original period curve. No action is defined by
transport; these are explicit columns and genuine torsion bases. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open GeneralLinearTwoAwayFromPCompactness

 def periodLevelBasisChange (N : ℕ) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) :=
  (LinearEquiv.finTwoArrow (ZMod N) (ZMod N)).symm.toAddEquiv.trans
    ((Matrix.GeneralLinearGroup.toLin C).toLinearEquiv.toAddEquiv.trans
      (LinearEquiv.finTwoArrow (ZMod N) (ZMod N)).toAddEquiv)

 theorem periodLevelBasisChange_apply (N : ℕ) (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N))
    (x : ZMod N × ZMod N) :
    periodLevelBasisChange N C x =
      (C 0 0*x.1+C 0 1*x.2,C 1 0*x.1+C 1 1*x.2) := by
  change ((Matrix.mulVec C.val ![x.1,x.2]) 0,(Matrix.mulVec C.val ![x.1,x.2]) 1) = _
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

 def periodLevelMatrixTorsionEquiv (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    (ZMod N × ZMod N) ≃+ Submodule.torsionBy ℤ (model J).toAffine.Point (N:ℤ) :=
  (periodLevelBasisChange N C).trans (periodLevelTorsionEquiv J N hN)

 def periodLevelMatrixPoint (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) (x : ZMod N × ZMod N) :
    (model J).toAffine.Point := (periodLevelMatrixTorsionEquiv J N hN C x).val

 theorem periodLevelMatrixPoint_first (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    periodLevelMatrixPoint J N hN C (1,0) = periodLevelPoint J N (C 0 0).val (C 1 0).val := by
  change (periodLevelTorsionMap J N hN (periodLevelBasisChange N C (1,0))).val = _
  rw [periodLevelBasisChange_apply]
  simp only [mul_one,mul_zero,add_zero]
  rfl

 theorem periodLevelMatrixPoint_second (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    periodLevelMatrixPoint J N hN C (0,1) = periodLevelPoint J N (C 0 1).val (C 1 1).val := by
  change (periodLevelTorsionMap J N hN (periodLevelBasisChange N C (0,1))).val = _
  rw [periodLevelBasisChange_apply]
  simp only [mul_one,mul_zero,zero_add]
  rfl

 theorem periodLevelPoint_lower (J : HodgeDomain) (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (a b : ℤ) : r • periodLevelPoint J (r*m) a b = periodLevelPoint J m a b := by
  unfold periodLevelPoint
  rw [← map_nsmul]
  congr 1
  simp only [nsmul_eq_mul,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm),Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]

 theorem periodMatrixEntry_reduce {m N : ℕ} [NeZero N] (hmN : m ∣ N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hCB : Matrix.GeneralLinearGroup.map (ZMod.castHom hmN (ZMod m)) C = B) (i j : Fin 2) :
    ((C i j).val : ZMod m) = B i j := by
  have h := congrArg (fun D : Matrix.GeneralLinearGroup (Fin 2) (ZMod m) => D i j) hCB
  change (ZMod.castHom hmN (ZMod m)) (C i j) = B i j at h
  have h' : (ZMod.castHom hmN (ZMod m)) ((C i j).val : ZMod N) = B i j := by simpa using! h
  simpa only [map_natCast] using! h'

 theorem periodLevelMatrixPoint_lower_first (J : HodgeDomain) (m r : ℕ)
    (hm : 0 < m) (hr : 0 < r)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (r*m)))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hCB : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_left m r) (ZMod m)) C = B) :
    r • periodLevelMatrixPoint J (r*m) (Nat.mul_pos hr hm) C (1,0) =
      periodLevelMatrixPoint J m hm B (1,0) := by
  letI : NeZero (r*m) := ⟨Nat.ne_of_gt (Nat.mul_pos hr hm)⟩
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [periodLevelMatrixPoint_first,periodLevelMatrixPoint_first,periodLevelPoint_lower J m r hm hr]
  apply periodLevelPoint_congr J m hm
  · simpa using! periodMatrixEntry_reduce (dvd_mul_left m r) C B hCB 0 0
  · simpa using! periodMatrixEntry_reduce (dvd_mul_left m r) C B hCB 1 0

 theorem periodLevelMatrixPoint_lower_second (J : HodgeDomain) (m r : ℕ)
    (hm : 0 < m) (hr : 0 < r)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (r*m)))
    (B : Matrix.GeneralLinearGroup (Fin 2) (ZMod m))
    (hCB : Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_left m r) (ZMod m)) C = B) :
    r • periodLevelMatrixPoint J (r*m) (Nat.mul_pos hr hm) C (0,1) =
      periodLevelMatrixPoint J m hm B (0,1) := by
  letI : NeZero (r*m) := ⟨Nat.ne_of_gt (Nat.mul_pos hr hm)⟩
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [periodLevelMatrixPoint_second,periodLevelMatrixPoint_second,periodLevelPoint_lower J m r hm hr]
  apply periodLevelPoint_congr J m hm
  · simpa using! periodMatrixEntry_reduce (dvd_mul_left m r) C B hCB 0 1
  · simpa using! periodMatrixEntry_reduce (dvd_mul_left m r) C B hCB 1 1

 def awayPeriodLevelPoint (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (N : ℕ) (hN : 0 < N) (hNp : Nat.Coprime N p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (x : ZMod N × ZMod N) : (model J).toAffine.Point :=
  periodLevelMatrixPoint J N hN (awayIntegralMatrixResidue p hp N (Nat.ne_of_gt hN) hNp k) x

 theorem awayPeriodLevelPoint_lower_first (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hmp : Nat.Coprime m p) (hrmp : Nat.Coprime (r*m) p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    r • awayPeriodLevelPoint p hp J (r*m) (Nat.mul_pos hr hm) hrmp k (1,0) =
      awayPeriodLevelPoint p hp J m hm hmp k (1,0) := by
  exact periodLevelMatrixPoint_lower_first J m r hm hr _ _
    (awayIntegralMatrixResidue_reduce p hp m (r*m) (Nat.ne_of_gt hm)
      (Nat.ne_of_gt (Nat.mul_pos hr hm)) hmp hrmp (dvd_mul_left m r) k)

 theorem awayPeriodLevelPoint_lower_second (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (hmp : Nat.Coprime m p) (hrmp : Nat.Coprime (r*m) p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    r • awayPeriodLevelPoint p hp J (r*m) (Nat.mul_pos hr hm) hrmp k (0,1) =
      awayPeriodLevelPoint p hp J m hm hmp k (0,1) := by
  exact periodLevelMatrixPoint_lower_second J m r hm hr _ _
    (awayIntegralMatrixResidue_reduce p hp m (r*m) (Nat.ne_of_gt hm)
      (Nat.ne_of_gt (Nat.mul_pos hr hm)) hmp hrmp (dvd_mul_left m r) k)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelMatrixTorsionEquiv
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelMatrixPoint_lower_first
#print axioms VasiuICM.StandardModularPeriodUniformization.periodLevelMatrixPoint_lower_second

#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodLevelPoint_lower_first
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodLevelPoint_lower_second
