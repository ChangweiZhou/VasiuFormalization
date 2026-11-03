import RequestProject.Reuse.WittRelativeKernelDividedFinite

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
local notation "K" => RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)

theorem wittRelativeKernelDividedFrobenius_restricted (hK : (RingHom.ker f)^2=⊥)
    (J : Ideal A) (N : ℕ) (hJ : J^N=⊥) (hker : RingHom.ker f ≤ J)
    (z : K) (hz : (z : WittVector p A) ∈ wittRestrictedIdeal p A J) :
    (wittRelativeKernelDividedFrobenius p A B f hK z : WittVector p A) ∈
      wittRestrictedIdeal p A J := by
  apply wittRestrictedIdeal_mem_of_finite_support
  · intro n
    rw [wittRelativeKernelDividedFrobenius_coeff]
    exact hker ((wittRelativeMapKernel_coeff_iff p A B f z).mp z.property (n+1))
  · exact wittRelativeKernelDividedFrobenius_finite_support p A B f hK z
      (wittRestrictedIdeal_nilpotent_finite_support p A J N hJ z hz)

theorem wittRelativeKernelDividedFrobenius_restricted_nilpotent (hK : (RingHom.ker f)^2=⊥)
    (J : Ideal A) (N : ℕ) (hJ : J^N=⊥)
    (z : K) (hz : (z : WittVector p A) ∈ wittRestrictedIdeal p A J) :
    ∃ r : ℕ, ((wittRelativeKernelDividedFrobenius p A B f hK)^[r]) z = 0 :=
  wittRelativeKernelDividedFrobenius_locally_nilpotent p A B f hK z
    (wittRestrictedIdeal_nilpotent_finite_support p A J N hJ z hz)
end VasiuICM
