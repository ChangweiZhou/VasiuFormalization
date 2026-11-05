import RequestProject.Reuse.TwistedVerschiebungIteration
import Mathlib.RingTheory.WittVector.Frobenius
noncomputable section
namespace VasiuICM
universe uA
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
theorem wittFullTwistedCoefficientPower_constant :
    ∀ n : ℕ, (WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) = WittVector.ghostComponent n := by
  intro n
  induction n with
  | zero =>
    apply RingHom.ext
    intro x
    change x.coeff 0 = WittVector.ghostComponent 0 x
    rw [WittVector.ghostComponent_apply, aeval_wittPolynomial,
      Finset.range_one, Finset.sum_singleton, pow_zero, pow_zero, pow_one, one_mul]
  | succ n ih =>
    apply RingHom.ext
    intro x
    change (WittVector.constantCoeff : (WittVector p A) →+* A) ((twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) ((WittVector.frobenius (p := p) (R := A)) x)) = WittVector.ghostComponent (n+1) x
    exact (congrArg (fun f : (WittVector p A) →+* A => f ((WittVector.frobenius (p := p) (R := A)) x)) ih).trans
      (WittVector.ghostComponent_frobenius n x)

theorem wittFullTwistedCoefficientPower_constant_charP :
    [CharP A p] → ∀ (n : ℕ) (x : (WittVector p A)), (WittVector.constantCoeff : (WittVector p A) →+* A) ((twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) x) = x.coeff 0 ^ (p^n) := by
  intro inst n
  induction n with
  | zero => intro x; simp only [twistedCoefficientPower_zero, RingHom.id_apply, pow_zero, pow_one]; rfl
  | succ n ih =>
    intro x
    change (WittVector.constantCoeff : (WittVector p A) →+* A) ((twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) n) ((WittVector.frobenius (p := p) (R := A)) x)) = x.coeff 0 ^ (p^(n+1))
    rw [ih, WittVector.coeff_frobenius_charP, ← pow_mul, Nat.pow_succ']

theorem wittFull_p_mem_constantKernel :
    [CharP A p] → (p : (WittVector p A)) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  intro inst
  change (WittVector.constantCoeff : (WittVector p A) →+* A) (p : (WittVector p A)) = 0
  rw [map_natCast, CharP.cast_eq_zero]

theorem wittFull_constantKernel_sup_p :
    [CharP A p] → (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A)) = (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
  intro inst
  apply sup_eq_left.mpr
  exact (Ideal.span_singleton_le_iff_mem _).mpr (wittFull_p_mem_constantKernel p A)

end VasiuICM
