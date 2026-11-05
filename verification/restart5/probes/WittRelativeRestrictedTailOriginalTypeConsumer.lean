import RequestProject.Reuse.WittRelativeRestrictedTail
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
  (f : A →+* B) (h : (RingHom.ker f)^2 = ⊥)
local notation "J" => wittRestrictedIdeal p A (RingHom.ker f)
local notation "K" => RingHom.ker (WittVector.map f : WittVector p A →+* WittVector p B)

def consumer_wittRelativeRestrictedToKernel : J →ₗ[WittVector p A] K := by
  exact wittRelativeRestrictedToKernel p A B f

def consumer_wittRelativeRestrictedTail : J →ₛₗ[WittVector.frobenius (p := p) (R := A)] J := by
  exact wittRelativeRestrictedTail p A B f h

theorem consumer_wittRelativeRestrictedTail_coeff (z : J) (n : ℕ) :
    (wittRelativeRestrictedTail p A B f h z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := by
  exact wittRelativeRestrictedTail_coeff p A B f h z n

theorem consumer_wittRelativeRestrictedTail_iterate_coeff (z : J) (r n : ℕ) :
    (((wittRelativeRestrictedTail p A B f h)^[r]) z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+r) := by
  exact wittRelativeRestrictedTail_iterate_coeff p A B f h z r n

theorem consumer_wittRelativeRestrictedTail_locally_nilpotent (z : J) :
    ∃ r : ℕ, ((wittRelativeRestrictedTail p A B f h)^[r]) z = 0 := by
  exact wittRelativeRestrictedTail_locally_nilpotent p A B f h z

variable (R : Type*) [CommRing R] (s : R →+* WittVector p A) (τ : R →+* R)
  (hτ : ∀ r : R, s (τ r) = WittVector.frobenius (s r))

def consumer_wittRelativeRestrictedTailScalar :
    letI := Module.compHom J s;
    J →ₛₗ[τ] J := by
  exact wittRelativeRestrictedTailScalar p A B f h R s τ hτ

theorem consumer_wittRelativeRestrictedTailScalar_coeff (z : J) (n : ℕ) :
    letI := Module.compHom J s;
    (wittRelativeRestrictedTailScalar p A B f h R s τ hτ z : WittVector p A).coeff n =
      (z : WittVector p A).coeff (n+1) := by
  exact wittRelativeRestrictedTailScalar_coeff p A B f h R s τ hτ z n

theorem consumer_wittRelativeRestrictedTailScalar_locally_nilpotent (z : J) :
    letI := Module.compHom J s;
    ∃ r : ℕ, ((wittRelativeRestrictedTailScalar p A B f h R s τ hτ)^[r]) z = 0 := by
  exact wittRelativeRestrictedTailScalar_locally_nilpotent p A B f h R s τ hτ z

end VasiuICM
