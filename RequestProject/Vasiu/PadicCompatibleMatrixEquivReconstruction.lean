import RequestProject.Vasiu.PadicCompatibleMatrixReconstruction

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM

theorem padicCompatibleMatrices_overRingEquiv_exists {q : ℕ} [Fact q.Prime]
    {R : Type*} [CommRing R] (e : R ≃+* PadicInt q)
    (A : ∀ k : ℕ, Matrix.GeneralLinearGroup (Fin 2) (ZMod (q^k)))
    (ha : ∀ k : ℕ, Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow q (Nat.le_succ k)) (ZMod (q^k))) (A (k+1)) = A k) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 2) R,
      ∀ k, Matrix.GeneralLinearGroup.map ((PadicInt.toZModPow k).comp e.toRingHom) M = A k := by
  obtain ⟨M,hM⟩ := padicCompatibleMatrices_exists A ha
  refine ⟨Matrix.GeneralLinearGroup.map e.symm.toRingHom M,fun k => ?_⟩
  rw [← hM k]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change PadicInt.toZModPow k (e (e.symm (M.val i j))) = PadicInt.toZModPow k (M.val i j)
  rw [RingEquiv.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.padicCompatibleMatrices_overRingEquiv_exists
