import RequestProject.Reuse.IdealNormalFeedbackColumnCoefficients
import RequestProject.Reuse.FiniteSemilinearMatrixNilpotence
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace VasiuICM
open scoped BigOperators
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "b" => Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t)
local notation "b'" => Module.Basis.prod (Pi.basisFun A l') (Pi.basisFun A t')
local notation "C" => l ⊕ t
local notation "R" => l' ⊕ t'

/-- Explicit coefficients, independently of the correction input. -/
def idealNormalFeedbackCoefficients (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') :
    (C × R) → (C × R) → A := fun ji cr =>
  (b).repr (U.symm (b ji.1)) cr.1 * (b').repr (U' (b' cr.2)) ji.2 *
    idealNormalFeedbackWeight A p l t l' t' cr.1 cr.2

def idealNormalFeedbackValue (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P')
    (x : C × R → K) : C × R → K :=
  finiteSemilinearMatrixValue A σ K T (idealNormalFeedbackCoefficients A p l t l' t' U U') x

variable (hσ : ∀ z : K, σ (z:A) = (p:A)*(T z:A))
  (hD : ∀ z : K, D ⟨(z:A),hKI z.property⟩ = (T z:A))

include hσ hD in
theorem idealNormalFeedbackValue_coe
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (x : C × R → K) (j : C) (i : R) :
    (idealNormalFeedbackValue A p K σ T l t l' t' U U' x (j,i) : A) =
      (b').repr (idealNormalFeedbackLinearMap A p I K hKI σ D l t l' t' U U' x (b j)) i := by
  have hc := idealNormalFeedbackLinearMap_coefficient A p I K hKI σ D T l t l' t' hσ hD U U' x j i
  rw [hc]
  change K.subtype (∑ cr : C × R,
    idealNormalFeedbackCoefficients A p l t l' t' U U' (j,i) cr • T (x cr)) = _
  rw [map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c hc'
  apply Finset.sum_congr rfl
  intro r hr
  rfl

end VasiuICM
