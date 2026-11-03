import RequestProject.Reuse.WittRestrictedNilpotentIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)

theorem wittRelativeMapKernel_coeff_iff (w : WittVector p A) :
    w ∈ RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B) ↔
      ∀ n, w.coeff n ∈ RingHom.ker f :=
  WittVector.map_eq_zero_iff f

theorem wittRelativeMapKernel_restricted_iff (J : Ideal A) (N : ℕ)
    (hJ : J^N = ⊥) (hker : RingHom.ker f ≤ J) (w : WittVector p A) :
    (w ∈ RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B) ∧
      w ∈ wittRestrictedIdeal p A J) ↔
    (∀ n, w.coeff n ∈ RingHom.ker f) ∧ (∃ M : ℕ, ∀ n ≥ M, w.coeff n = 0) := by
  constructor
  · rintro ⟨hk,hrest⟩
    exact ⟨(wittRelativeMapKernel_coeff_iff p A B f w).mp hk,
      wittRestrictedIdeal_nilpotent_finite_support p A J N hJ w hrest⟩
  · rintro ⟨hc,ht⟩
    exact ⟨(wittRelativeMapKernel_coeff_iff p A B f w).mpr hc,
      wittRestrictedIdeal_mem_of_finite_support p A J w (fun n => hker (hc n)) ht⟩
end VasiuICM
