import RequestProject.Verified.SeparatedSpectrumProjectors

/-!
# Polynomial projectors in commuting endomorphisms

This file verifies the polynomial-evaluation commutation step used in the
finite generating-family refinement of the `p`-Lie-recoverable torus argument
in Vasiu, Addenda and Errata §AE.3.
-/

namespace VasiuICM

universe uR uM

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- **Commuting-polynomial step in the finite-family argument of AE.3.**
Polynomials evaluated at two commuting integral Lie endomorphisms commute. -/
theorem polynomialAtEnd_commute_of_commute (H₁ H₂ : Module.End R M)
    (f g : Polynomial R) (h : Commute H₁ H₂) :
    Commute (polynomialAtEnd H₁ f) (polynomialAtEnd H₂ g) := by
  unfold polynomialAtEnd
  suffices ∀ n m : ℕ, Commute (H₁ ^ n) (H₂ ^ m) by
    rw [Commute]
    simp only [Polynomial.eval₂_eq_sum_range, SemiconjBy]
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h4 : Commute (H₁ ^ j) (H₂ ^ i) := this j i
    have hc' : ∀ (r : R) (f : Module.End R M), Commute f ((algebraMap R (Module.End R M)) r) := by
      intro r f
      exact (Algebra.commutes r f).symm
    have c := Algebra.commutes (g.coeff i) (H₁ ^ j)
    have d := Algebra.commutes (f.coeff j) (H₂ ^ i)
    have step1 : H₁ ^ j * ((algebraMap R (Module.End R M)) (g.coeff i) * H₂ ^ i) =
        (algebraMap R (Module.End R M)) (g.coeff i) * (H₂ ^ i * H₁ ^ j) := by
      rw [← mul_assoc, c.symm, ← mul_assoc, mul_assoc _ _ _, h4.eq, ← mul_assoc]
    show (algebraMap R (Module.End R M)) (f.coeff j) * H₁ ^ j * ((algebraMap R (Module.End R M)) (g.coeff i) * H₂ ^ i) =
        (algebraMap R (Module.End R M)) (g.coeff i) * H₂ ^ i * ((algebraMap R (Module.End R M)) (f.coeff j) * H₁ ^ j)
    rw [mul_assoc, step1]
    -- Goal: a * (b * (y * x)) = (b * y) * (a * x)
    rw [← mul_assoc, hc' (g.coeff i) ((algebraMap R (Module.End R M)) (f.coeff j)), mul_assoc]
    -- Goal: b * (a * (y * x)) = (b * y) * (a * x)
    rw [← mul_assoc ((algebraMap R (Module.End R M)) (f.coeff j)) (H₂ ^ i) (H₁ ^ j), d, mul_assoc]
    -- Goal: b * (y * (a * x)) = (b * y) * (a * x)
    rw [← mul_assoc]
  intro n
  induction n with
  | zero => simp [Commute]
  | succ n ih =>
    intro m
    have hH1_H2m : Commute H₁ (H₂ ^ m) := by
      induction m with
      | zero => simp [Commute]
      | succ m ihm => simp [pow_succ]; exact Commute.mul_right ihm h
    simp [pow_succ]
    exact Commute.mul_left (ih m) hH1_H2m

end VasiuICM

#print axioms VasiuICM.polynomialAtEnd_commute_of_commute
