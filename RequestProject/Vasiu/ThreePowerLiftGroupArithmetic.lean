import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Basic

/-! Explicit power-label arithmetic for lifting a full N-basis through [3].
This is a group calculation, not a scheme coverage or basis assumption. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.ThreePowerLiftGroupArithmetic
variable {M : Type*} [CommGroup M]

def labels (N : ℕ) (A B : M) (z : Fin N × Fin N) : M := A^z.1.val * B^z.2.val

theorem labels_cube (A B : M) (i j : ℕ) :
    (A^i*B^j)^3 = (A^3)^i*(B^3)^j := by
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm i 3, Nat.mul_comm j 3]

theorem labels_decompose (N : ℕ) (A B : M) (i j : ℕ) :
    A^i*B^j = (A^(i%N)*B^(j%N))*((A^N)^(i/N)*(B^N)^(j/N)) := by
  calc
    _ = A^(i%N+N*(i/N))*B^(j%N+N*(j/N)) := by
      rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by
      simp only [pow_add, pow_mul]
      ac_rfl

theorem upper_labels_injective (N : ℕ) (hN : 0 < N) (A B : M)
    (hA : A^(3*N)=1) (hB : B^(3*N)=1)
    (hold : Function.Injective (labels N (A^3) (B^3)))
    (hlower : Function.Injective (labels 3 (A^N) (B^N))) :
    Function.Injective (labels (3*N) A B) := by
  intro z w he
  let rz : Fin N × Fin N := (⟨z.1.val%N,Nat.mod_lt _ hN⟩,⟨z.2.val%N,Nat.mod_lt _ hN⟩)
  let rw' : Fin N × Fin N := (⟨w.1.val%N,Nat.mod_lt _ hN⟩,⟨w.2.val%N,Nat.mod_lt _ hN⟩)
  have hA' : (A^3)^N=1 := by simpa only [← pow_mul] using! hA
  have hB' : (B^3)^N=1 := by simpa only [← pow_mul] using! hB
  have hr : rz=rw' := by
    apply hold
    have hc := congrArg (fun t : M => t^3) he
    change (A^z.1.val*B^z.2.val)^3=(A^w.1.val*B^w.2.val)^3 at hc
    rw [labels_cube,labels_cube] at hc
    rw [pow_eq_pow_mod z.1.val hA',pow_eq_pow_mod z.2.val hB',
      pow_eq_pow_mod w.1.val hA',pow_eq_pow_mod w.2.val hB'] at hc
    exact hc
  have hr1 : z.1.val%N=w.1.val%N := congrArg (fun t : Fin N × Fin N => t.1.val) hr
  have hr2 : z.2.val%N=w.2.val%N := congrArg (fun t : Fin N × Fin N => t.2.val) hr
  have hqbound (k : Fin (3*N)) : k.val/N < 3 := by
    apply (Nat.div_lt_iff_lt_mul hN).mpr
    simpa only [Nat.mul_comm] using! k.isLt
  let qz : Fin 3 × Fin 3 := (⟨z.1.val/N,hqbound z.1⟩,⟨z.2.val/N,hqbound z.2⟩)
  let qw : Fin 3 × Fin 3 := (⟨w.1.val/N,hqbound w.1⟩,⟨w.2.val/N,hqbound w.2⟩)
  have hq : qz=qw := by
    apply hlower
    change A^z.1.val*B^z.2.val=A^w.1.val*B^w.2.val at he
    rw [labels_decompose N A B z.1.val z.2.val,
      labels_decompose N A B w.1.val w.2.val,hr1,hr2] at he
    exact mul_left_cancel he
  have hq1 : z.1.val/N=w.1.val/N := congrArg (fun t : Fin 3 × Fin 3 => t.1.val) hq
  have hq2 : z.2.val/N=w.2.val/N := congrArg (fun t : Fin 3 × Fin 3 => t.2.val) hq
  apply Prod.ext <;> apply Fin.ext
  · calc
      z.1.val = z.1.val%N+N*(z.1.val/N) := (Nat.mod_add_div _ _).symm
      _ = w.1.val%N+N*(w.1.val/N) := by rw [hr1,hq1]
      _ = w.1.val := Nat.mod_add_div _ _
  · calc
      z.2.val = z.2.val%N+N*(z.2.val/N) := (Nat.mod_add_div _ _).symm
      _ = w.2.val%N+N*(w.2.val/N) := by rw [hr2,hq2]
      _ = w.2.val := Nat.mod_add_div _ _

theorem upper_labels_span (N : ℕ) (hN : 0 < N) (A B : M)
    (hold : ∀ T : M, T^N=1 → ∃z:Fin N×Fin N, labels N (A^3) (B^3) z=T)
    (hlower : ∀ T : M, T^3=1 → ∃z:Fin 3×Fin 3, labels 3 (A^N) (B^N) z=T)
    (T : M) (hT : T^(3*N)=1) :
    ∃z:Fin (3*N)×Fin (3*N), labels (3*N) A B z=T := by
  obtain ⟨i,hi⟩ := hold (T^3) (by simpa only [← pow_mul] using! hT)
  let U := A^i.1.val*B^i.2.val
  have hU : U^3=T^3 := by
    change (A^i.1.val*B^i.2.val)^3=T^3
    rw [labels_cube]
    exact hi
  have hres : (T*U⁻¹)^3=1 := by rw [mul_pow,inv_pow,hU,mul_inv_cancel]
  obtain ⟨j,hj⟩ := hlower (T*U⁻¹) hres
  have hbound (a : Fin N) (c : Fin 3) : a.val+N*c.val < 3*N := by
    have hh := Nat.mul_le_mul_left N (show c.val+1 ≤ 3 by omega)
    simp only [Nat.mul_add,Nat.mul_one] at hh
    have ha := a.isLt
    omega
  refine ⟨(⟨i.1.val+N*j.1.val,hbound i.1 j.1⟩,⟨i.2.val+N*j.2.val,hbound i.2 j.2⟩),?_⟩
  change A^(i.1.val+N*j.1.val)*B^(i.2.val+N*j.2.val)=T
  calc
    _ = U*labels 3 (A^N) (B^N) j := by
      dsimp only [U,labels]
      simp only [pow_add,pow_mul]
      ac_rfl
    _ = U*(T*U⁻¹) := by rw [hj]
    _ = T := by rw [mul_left_comm,mul_inv_cancel,mul_one]

end VasiuICM.ThreePowerLiftGroupArithmetic
#print axioms VasiuICM.ThreePowerLiftGroupArithmetic.upper_labels_injective
#print axioms VasiuICM.ThreePowerLiftGroupArithmetic.upper_labels_span
