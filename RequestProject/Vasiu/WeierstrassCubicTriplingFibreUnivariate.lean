import RequestProject.Vasiu.WeierstrassCubicTriplingFibrePolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-! # The explicit degree-nine algebra for a nonzero marked tripling fibre

The X coordinate satisfies the actual monic numerator equation. The Y
coordinate is recovered using the proved unit coefficient of Omega. This
constructs coordinates on the genuine cubic over the original coefficient
ring; it does not assert a scheme comparison or a group interpretation.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open TripleFormula PolyNormalForm Polynomial
universe u
variable {A : Type u} [CommRing A]

def fibreXPolynomial (a1 a3 p : A) : A[X] :=
  npoly (C a1) (C a3) X - C p * psi3 (C a1) (C a3) X ^ 2

private theorem npoly_expanded (a1 a3 x : A) :
    npoly a1 a3 x = x ^ 9 - 6 * a1 * a3 * x ^ 7 -
      (a1 ^ 3 * a3 + 24 * a3 ^ 2) * x ^ 6 - 6 * a1 ^ 2 * a3 ^ 2 * x ^ 5 -
      3 * a1 * a3 ^ 3 * x ^ 4 + (a1 ^ 3 * a3 ^ 3 + 3 * a3 ^ 4) * x ^ 3 +
      3 * a1 ^ 2 * a3 ^ 4 * x ^ 2 + 3 * a1 * a3 ^ 5 * x + a3 ^ 6 := by
  unfold npoly psi3
  ring

theorem fibreXPolynomial_monic (a1 a3 p : A) : (fibreXPolynomial a1 a3 p).Monic := by
  rw [fibreXPolynomial, npoly_expanded]
  unfold psi3
  monicity!

theorem fibreXPolynomial_natDegree [Nontrivial A] (a1 a3 p : A) :
    (fibreXPolynomial a1 a3 p).natDegree = 9 := by
  rw [fibreXPolynomial, npoly_expanded]
  unfold psi3
  compute_degree!

abbrev AffineMarkedFibreRing (a1 a3 p : A) := AdjoinRoot (fibreXPolynomial a1 a3 p)

def fibreRoot (a1 a3 p : A) : AffineMarkedFibreRing a1 a3 p :=
  AdjoinRoot.root (fibreXPolynomial a1 a3 p)

instance fibreRing_free (a1 a3 p : A) : Module.Free A (AffineMarkedFibreRing a1 a3 p) :=
  (fibreXPolynomial_monic a1 a3 p).free_adjoinRoot

instance fibreRing_finite (a1 a3 p : A) : Module.Finite A (AffineMarkedFibreRing a1 a3 p) :=
  (fibreXPolynomial_monic a1 a3 p).finite_adjoinRoot

-- Mathlib v4.31.0: the polynomial identity needs more heartbeats.
set_option maxHeartbeats 1000000 in
theorem fibreRoot_equation (a1 a3 p : A) :
    npoly (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p) =
      algebraMap A _ p * psi3 (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p) ^ 2 := by
  -- (Mathlib v4.31.0) evaluate the defining polynomial at the root through `eval₂`.
  simp only [npoly, psi3, fibreRoot, AdjoinRoot.algebraMap_eq]
  have h := AdjoinRoot.eval₂_root (fibreXPolynomial a1 a3 p)
  generalize AdjoinRoot.root (fibreXPolynomial a1 a3 p) = r at h ⊢
  generalize AdjoinRoot.of (fibreXPolynomial a1 a3 p) = ι at h ⊢
  simp only [fibreXPolynomial, npoly, psi3, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
    eval₂_X, eval₂_ofNat] at h
  linear_combination h

private theorem map_discriminant {B : Type*} [CommRing B] (f : A →+* B) (a1 a3 : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsUnit ((f a3) ^ 3 * ((f a1) ^ 3 - 27 * f a3)) := by
  simpa only [map_mul, map_sub, map_pow, map_ofNat] using! hΔ.map f

theorem fibreRoot_psi_isUnit (a1 a3 p : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsUnit (psi3 (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p)) :=
  psi_isUnit_of_fibre_X _ _ _ _ (map_discriminant _ _ _ hΔ) (fibreRoot_equation a1 a3 p)

theorem fibreRoot_K_isUnit (a1 a3 p q : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
    (hD : IsUnit (2 * q + a1 * p + a3)) :
    IsUnit (omegaYCoefficient (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p)) := by
  apply omegaYCoefficient_isUnit_of_fibre_X _ _ _ (algebraMap A _ p) (algebraMap A _ q)
    (map_discriminant _ _ _ hΔ) _ _ (fibreRoot_equation a1 a3 p)
  · simpa only [map_add, map_mul, map_pow] using! congrArg (algebraMap A (AffineMarkedFibreRing a1 a3 p)) hP
  · simpa only [map_add, map_mul, map_ofNat] using! hD.map (algebraMap A (AffineMarkedFibreRing a1 a3 p))

/-- The actual Y coordinate in the monic X-fibre algebra. -/
def fibreY (a1 a3 p q : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
    (hD : IsUnit (2 * q + a1 * p + a3)) : AffineMarkedFibreRing a1 a3 p :=
  (algebraMap A _ q * psi3 (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p) ^ 3 -
    omegaConstant (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p)) *
      ↑(fibreRoot_K_isUnit a1 a3 p q hΔ hP hD).unit⁻¹


/-- The actual affine numerator equation before imposing the source cubic. -/
theorem omega_affine_identity (a1 a3 x y : A) :
    omegaPoly a1 a3 x y ^ 2 +
      (a1 * npoly a1 a3 x * psi3 a1 a3 x + a3 * psi3 a1 a3 x ^ 3) *
        omegaPoly a1 a3 x y - npoly a1 a3 x ^ 3 =
      omegaYCoefficient a1 a3 x ^ 2 *
        (y ^ 2 + a1 * x * y + a3 * y - x ^ 3) := by
  simp only [omegaYCoefficient, omegaPoly, OMEGA,
    ev4, ev3, ev2, ev1, peval, npoly, psi3]
  push_cast
  ring

variable (a1 a3 p q : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
variable (hP : q ^ 2 + a1 * p * q + a3 * q = p ^ 3)
variable (hD : IsUnit (2 * q + a1 * p + a3))

theorem fibreY_omega :
    omegaPoly (algebraMap A _ a1) (algebraMap A _ a3)
      (fibreRoot a1 a3 p) (fibreY a1 a3 p q hΔ hP hD) =
        algebraMap A _ q * psi3 (algebraMap A _ a1) (algebraMap A _ a3)
          (fibreRoot a1 a3 p) ^ 3 := by
  have hinv := IsUnit.mul_val_inv (fibreRoot_K_isUnit a1 a3 p q hΔ hP hD)
  rw [omega_linear, fibreY]
  linear_combination
    (algebraMap A (AffineMarkedFibreRing a1 a3 p) q *
      psi3 (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p) ^ 3 -
      omegaConstant (algebraMap A _ a1) (algebraMap A _ a3) (fibreRoot a1 a3 p)) * hinv

theorem fibreY_curve :
    fibreY a1 a3 p q hΔ hP hD ^ 2 +
        algebraMap A _ a1 * fibreRoot a1 a3 p * fibreY a1 a3 p q hΔ hP hD +
        algebraMap A _ a3 * fibreY a1 a3 p q hΔ hP hD = fibreRoot a1 a3 p ^ 3 := by
  apply sub_eq_zero.mp
  apply ((fibreRoot_K_isUnit a1 a3 p q hΔ hP hD).pow 2).mul_left_eq_zero.mp
  rw [mul_comm, ← omega_affine_identity, fibreY_omega, fibreRoot_equation]
  have hp := congrArg (algebraMap A (AffineMarkedFibreRing a1 a3 p)) hP
  simp only [map_add, map_mul, map_pow] at hp
  linear_combination
    psi3 (algebraMap A (AffineMarkedFibreRing a1 a3 p) a1) (algebraMap A _ a3)
      (fibreRoot a1 a3 p) ^ 6 * hp

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreXPolynomial_monic
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreRoot_K_isUnit

#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreY_omega
#print axioms VasiuICM.WeierstrassCubic.Tripling.fibreY_curve
