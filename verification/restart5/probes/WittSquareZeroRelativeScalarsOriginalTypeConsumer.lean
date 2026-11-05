import RequestProject.Reuse.WittSquareZeroRelativeScalars

set_option pp.universes true
noncomputable section
namespace WittSquareZeroRelativeScalarsOriginalConsumer
open VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
  (B : Type uB) [CommRing B] (f : A →+* B) (h : (RingHom.ker f)^2 = ⊥)
include h

theorem consume_wittSquareZeroRelative_frobenius_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    WittVector.frobenius (z : WittVector p A) = 0 :=
  VasiuICM.wittSquareZeroRelative_frobenius_zero p A B f h z

theorem consume_wittSquareZeroRelative_p_mul_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (p : WittVector p A) * (z : WittVector p A) = 0 :=
  VasiuICM.wittSquareZeroRelative_p_mul_zero p A B f h z

theorem consume_wittSquareZeroRelative_p_mul_tail_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (p : WittVector p A) *
      (wittRelativeRestrictedTail p A B f h z : WittVector p A) = 0 :=
  VasiuICM.wittSquareZeroRelative_p_mul_tail_zero p A B f h z


variable (R : Type*) [CommRing R] (s : R →+* WittVector p A) (τ : R →+* R)
  (hτ : ∀ r : R, s (τ r) = WittVector.frobenius (s r))

theorem consume_wittSquareZeroRelative_p_smul_tailScalar_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) s;
    (p : R) • wittRelativeRestrictedTailScalar p A B f h R s τ hτ z = 0 :=
  VasiuICM.wittSquareZeroRelative_p_smul_tailScalar_zero p A B f h R s τ hτ z

end WittSquareZeroRelativeScalarsOriginalConsumer
