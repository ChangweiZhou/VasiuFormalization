import RequestProject.Reuse.WittRestrictedIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittRestrictedIdeal_mem_of_finite_support (J : Ideal A) (w : WittVector p A)
    (hcoeff : ∀ n, w.coeff n ∈ J) (htail : ∃ M : ℕ, ∀ n ≥ M, w.coeff n = 0) :
    w ∈ wittRestrictedIdeal p A J := by
  refine ⟨hcoeff,?_⟩
  obtain ⟨M,hM⟩ := htail
  intro N
  exact ⟨M,fun n hn => (hM n hn).symm ▸ (J^N).zero_mem⟩

theorem wittRestrictedIdeal_nilpotent_finite_support (J : Ideal A) (N : ℕ)
    (hJ : J^N = ⊥) (w : WittVector p A) (hw : w ∈ wittRestrictedIdeal p A J) :
    ∃ M : ℕ, ∀ n ≥ M, w.coeff n = 0 := by
  obtain ⟨M,hM⟩ := hw.2 N
  refine ⟨M,?_⟩
  intro n hn
  have h := hM n hn
  rw [hJ] at h
  exact h

theorem wittRestrictedIdeal_nilpotent_iff (J : Ideal A) (N : ℕ)
    (hJ : J^N = ⊥) (w : WittVector p A) :
    w ∈ wittRestrictedIdeal p A J ↔
      (∀ n, w.coeff n ∈ J) ∧ (∃ M : ℕ, ∀ n ≥ M, w.coeff n = 0) := by
  constructor
  · intro hw
    exact ⟨hw.1,wittRestrictedIdeal_nilpotent_finite_support p A J N hJ w hw⟩
  · rintro ⟨hc,ht⟩
    exact wittRestrictedIdeal_mem_of_finite_support p A J w hc ht
end VasiuICM
