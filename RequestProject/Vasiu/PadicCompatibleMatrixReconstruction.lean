import RequestProject.Vasiu.PadicCompatibleResidueReconstruction
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Reconstruct both matrices and inverses from compatible finite GL2 matrices;
native residue separation proves the inverse identities. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicMatrix_residues_separate {q : ℕ} [Fact q.Prime]
    (A B : Matrix (Fin 2) (Fin 2) (PadicInt q))
    (h : ∀ k, A.map (PadicInt.toZModPow k) = B.map (PadicInt.toZModPow k)) : A = B := by
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (q^k)) => M i j) (h k)

theorem padicCompatibleMatrices_exists {q : ℕ} [Fact q.Prime]
    (A : ∀ k : ℕ, Matrix.GeneralLinearGroup (Fin 2) (ZMod (q^k)))
    (ha : ∀ k : ℕ, Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q^k))) (A (k+1)) = A k) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) (PadicInt q),
      ∀ k, Matrix.GeneralLinearGroup.map (PadicInt.toZModPow k) M = A k := by
  classical
  have he : ∀ i j : Fin 2, ∃ x : PadicInt q,
      ∀ k, PadicInt.toZModPow k x = (A k).val i j := by
    intro i j
    apply padicCompatibleResidues_exists
    intro k
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod (q^k)) => M.val i j) (ha k)
  have hi : ∀ i j : Fin 2, ∃ x : PadicInt q,
      ∀ k, PadicInt.toZModPow k x = (A k).inv i j := by
    intro i j
    apply padicCompatibleResidues_exists
    intro k
    have hk : Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q^k))) ((A (k+1))⁻¹) =
          (A k)⁻¹ := by rw [map_inv,ha k]
    exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod (q^k)) => M.val i j) hk
  choose M hM using he
  choose N hN using hi
  let M' : Matrix (Fin 2) (Fin 2) (PadicInt q) := M
  let N' : Matrix (Fin 2) (Fin 2) (PadicInt q) := N
  have hm (k : ℕ) : Matrix.map M' (PadicInt.toZModPow k) = (A k).val :=
    Matrix.ext (fun i j => hM i j k)
  have hn (k : ℕ) : Matrix.map N' (PadicInt.toZModPow k) = (A k).inv :=
    Matrix.ext (fun i j => hN i j k)
  have hMN : M'*N' = 1 := by
    apply padicMatrix_residues_separate
    intro k
    rw [Matrix.map_mul,hm,hn,Matrix.map_one (PadicInt.toZModPow k) (map_zero _) (map_one _)]
    exact (A k).val_inv
  have hNM : N'*M' = 1 := by
    apply padicMatrix_residues_separate
    intro k
    rw [Matrix.map_mul,hn,hm,Matrix.map_one (PadicInt.toZModPow k) (map_zero _) (map_one _)]
    exact (A k).inv_val
  refine ⟨⟨M',N',hMN,hNM⟩,fun k => ?_⟩
  apply Units.ext
  exact hm k

end VasiuICM
#print axioms VasiuICM.padicMatrix_residues_separate
#print axioms VasiuICM.padicCompatibleMatrices_exists
