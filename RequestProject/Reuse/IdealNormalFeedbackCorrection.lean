import RequestProject.Reuse.IdealNormalFeedbackValue
import RequestProject.Reuse.ElementwiseNilpotentCorrection

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (A : Type*) [CommRing A] (p : ℕ) (K : Ideal A)
  (σ : A →+* A) (T : K →ₛₗ[σ] K)
  (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "Z" => ((l ⊕ t) × (l' ⊕ t') → K)

def idealNormalFeedbackAddHom (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') : Z →+ Z where
  toFun := idealNormalFeedbackValue A p K σ T l t l' t' U U'
  map_zero' := by
    funext ji
    simp [idealNormalFeedbackValue, finiteSemilinearMatrixValue]
  map_add' x y := by
    funext ji
    simp only [idealNormalFeedbackValue, finiteSemilinearMatrixValue, Pi.add_apply,
      map_add, smul_add, Finset.sum_add_distrib]

theorem idealNormalFeedbackAddHom_apply (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (x : Z) :
    idealNormalFeedbackAddHom A p K σ T l t l' t' U U' x =
      idealNormalFeedbackValue A p K σ T l t l' t' U U' x := rfl

/-- Nilpotence is derived from the explicit coefficient matrix and nilpotence of T. -/
theorem idealNormalFeedbackAddHom_locally_nilpotent
    (hT : ∀ z : K, ∃ r : ℕ, T^[r] z = 0)
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') :
    ∀ x : Z, ∃ r : ℕ, (idealNormalFeedbackAddHom A p K σ T l t l' t' U U')^[r] x = 0 := by
  exact finiteSemilinearMatrixValue_locally_nilpotent A σ K T
    (idealNormalFeedbackCoefficients A p l t l' t' U U') hT

/-- Unique solution of the explicit coefficient correction equation.
Actual defect production and window-morphism reconstruction are separate. -/
theorem idealNormalFeedbackCorrection_existsUnique
    (hT : ∀ z : K, ∃ r : ℕ, T^[r] z = 0)
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (w : Z) :
    ∃! x : Z, x - idealNormalFeedbackValue A p K σ T l t l' t' U U' x = w := by
  exact additiveCorrection_existsUnique Z
    (idealNormalFeedbackAddHom A p K σ T l t l' t' U U')
    (idealNormalFeedbackAddHom_locally_nilpotent A p K σ T l t l' t' hT U U') w

end VasiuICM
