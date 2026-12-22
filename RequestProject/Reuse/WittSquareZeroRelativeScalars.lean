import RequestProject.Reuse.WittRelativeRestrictedTail
import RequestProject.Reuse.WittNilpotentKernelFrobenius

noncomputable section
namespace VasiuICM
universe uA uB
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A] [CharP A p]
  (B : Type uB) [CommRing B] (f : A →+* B) (h : (RingHom.ker f)^2 = ⊥)

include h

/-- One full Frobenius annihilates the square-zero relative ideal, including p=2. -/
theorem wittSquareZeroRelative_frobenius_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    WittVector.frobenius (z : WittVector p A) = 0 := by
  have hz : WittVector.map (Ideal.Quotient.mk (RingHom.ker f))
      (z : WittVector p A) = 0 := by
    apply (WittVector.map_eq_zero_iff (Ideal.Quotient.mk (RingHom.ker f))).mpr
    intro n
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (z.property.1 n)
  have hb : 2 ≤ p ^ 1 := by
    simpa only [pow_one] using! (Fact.out : Nat.Prime p).two_le
  simpa only [Function.iterate_one] using!
    wittQuotientKernel_frobenius_iterate_zero_of_bound p A (RingHom.ker f) 2 1 h hb z hz

/-- The same actual relative vectors are annihilated by the Witt scalar p. -/
theorem wittSquareZeroRelative_p_mul_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (p : WittVector p A) * (z : WittVector p A) = 0 := by
  rw [mul_comm, ← WittVector.verschiebung_frobenius,
    wittSquareZeroRelative_frobenius_zero p A B f h z, map_zero]

/-- The actual coefficient tail remains in the same square-zero relative ideal. -/
theorem wittSquareZeroRelative_p_mul_tail_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    (p : WittVector p A) *
      (wittRelativeRestrictedTail p A B f h z : WittVector p A) = 0 :=
  wittSquareZeroRelative_p_mul_zero p A B f h (wittRelativeRestrictedTail p A B f h z)

variable (R : Type*) [CommRing R] (s : R →+* WittVector p A) (τ : R →+* R)
  (hτ : ∀ r : R, s (τ r) = WittVector.frobenius (s r))

/-- Scalar restriction retains annihilation of the actual relative tail by p. -/
theorem wittSquareZeroRelative_p_smul_tailScalar_zero
    (z : wittRestrictedIdeal p A (RingHom.ker f)) :
    letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) s;
    (p : R) • wittRelativeRestrictedTailScalar p A B f h R s τ hτ z = 0 := by
  letI := Module.compHom (wittRestrictedIdeal p A (RingHom.ker f)) s
  apply Subtype.ext
  change s (p : R) * (wittRelativeRestrictedTail p A B f h z : WittVector p A) = 0
  rw [map_natCast]
  exact wittSquareZeroRelative_p_mul_tail_zero p A B f h z

end VasiuICM
