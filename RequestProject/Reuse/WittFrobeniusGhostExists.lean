import RequestProject.Reuse.FrobeniusGhostFinitePrefix
import RequestProject.Reuse.WittGhostPrefixUnique

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] (σ : A →+* A)

theorem wittFrobeniusGhost_exists (hp : IsRegular (p : A))
    (hσ : ∀ a : A, (p : A) ∣ σ a - a^p) (x : A) :
    ∃ w : WittVector p A, ∀ n, WittVector.ghostComponent n w = σ^[n] x := by
  classical
  choose c hc using frobeniusGhost_finite_prefix A p σ hσ x
  refine ⟨WittVector.mk p (fun n => c n n), ?_⟩
  intro n
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, hc n n le_rfl]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : c i i = c n i := wittGhost_prefix_unique p A hp (c i) (c n) i
    (fun j hj => (hc i j hj).symm.trans (hc n j (hj.trans hin)))
  simp only [WittVector.coeff_mk]
  rw [he]

theorem wittFrobeniusGhost_existsUnique (hp : IsRegular (p : A))
    (hσ : ∀ a : A, (p : A) ∣ σ a - a^p) (x : A) :
    ∃! w : WittVector p A, ∀ n, WittVector.ghostComponent n w = σ^[n] x := by
  obtain ⟨w, hw⟩ := wittFrobeniusGhost_exists p A σ hp hσ x
  refine ⟨w, hw, ?_⟩
  intro v hv
  apply wittGhost_injective_of_regular p A hp
  funext n
  exact (hv n).trans (hw n).symm

end VasiuICM
