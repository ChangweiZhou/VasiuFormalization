import RequestProject.Reuse.PolynomialDerivativeAtZeroPower

noncomputable section
namespace VasiuICM
open MvPolynomial
variable (R : Type*) [CommRing R] (ι : Type*)

theorem polynomialDerivativeAtZero_coefficient (v : ι) (f : MvPolynomial ι R) :
    constantCoeff (pderiv v f) = f.coeff (Finsupp.single v 1) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hn : (0 : ι →₀ ℕ) ≠ Finsupp.single v 1 := by
      intro h
      have hh := congrArg (fun d : ι →₀ ℕ => d v) h
      simpa using! hh
    simp [hn]
  | add f g hf hg => simp [hf,hg]
  | mul_X f j hf =>
    by_cases h : j = v
    · subst j
      simp [pderiv_mul,coeff_mul_X']
      rfl
    · simp [pderiv_mul,coeff_mul_X',h]
end VasiuICM
