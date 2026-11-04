import RequestProject.Reuse.BasisLinearCoordinateSum
import RequestProject.Reuse.IdealNormalKernelColumnRepresentation
import RequestProject.Reuse.SemilinearCorrectionBasisFormula
import RequestProject.Reuse.IdealNormalRepresentationBasis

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

def idealNormalFeedbackWeight : C → R → A
  | Sum.inl _, Sum.inl _ => p
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => (p:A)^2
  | Sum.inr _, Sum.inr _ => p

def idealNormalFeedbackColumns (x : C × R → K) : C → ((l' → K) × (t' → K)) :=
  fun c => (fun r => x (c,Sum.inl r), fun r => x (c,Sum.inr r))

variable (hσ : ∀ z : K, σ (z:A) = (p:A)*(T z:A))
  (hD : ∀ z : K, D ⟨(z:A),hKI z.property⟩ = (T z:A))

include hσ hD in
theorem idealNormalFeedback_representation_column
    (U' : P' ≃ₗ[A] P') (x : C × R → K) (c : C) (i : R) :
    (b').repr (idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U'
        (idealNormalFeedbackColumns A K l t l' t' x) (b c)) i =
      ∑ r, (idealNormalFeedbackWeight A p l t l' t' c r * (T (x (c,r)):A)) *
        (b').repr (U' (b' r)) i := by
  cases c with
  | inl c =>
    rw [idealNormalKernelColumnRepresentation_left A p I K hKI σ D T l t l' t' hσ hD]
    refine (basisLinearCoordinate_sum A P' b' U'.toLinearMap _ i).trans ?_
    apply Finset.sum_congr rfl
    intro r hr
    cases r <;> simp [idealNormalFeedbackWeight, idealNormalFeedbackColumns, Pi.basisFun_repr]
  | inr c =>
    rw [idealNormalKernelColumnRepresentation_right A p I K hKI σ D T l t l' t' hσ]
    refine (basisLinearCoordinate_sum A P' b' U'.toLinearMap _ i).trans ?_
    apply Finset.sum_congr rfl
    intro r hr
    cases r <;> simp [idealNormalFeedbackWeight, idealNormalFeedbackColumns, Pi.basisFun_repr]

/-- The concrete L(Phi(delta)) map, using the already constructed column map and its Q restriction. -/
def idealNormalFeedbackLinearMap (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (x : C × R → K) :
    P →ₗ[A] P' :=
  semilinearLinearizationCorrection A σ P P' b (idealNormalRepresentation A σ l t U)
    (idealNormalRepresentation_span A σ l t U)
    (idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U'
      (idealNormalFeedbackColumns A K l t l' t' x))

include hσ hD in
theorem idealNormalFeedbackLinearMap_coefficient
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P') (x : C × R → K) (j : C) (i : R) :
    (b').repr (idealNormalFeedbackLinearMap A p I K hKI σ D l t l' t' U U' x (b j)) i =
      ∑ c, ∑ r, ((b).repr (U.symm (b j)) c * (b').repr (U' (b' r)) i *
        idealNormalFeedbackWeight A p l t l' t' c r) * (T (x (c,r)):A) := by
  have h := semilinearLinearizationCorrection_basis_formula A σ P P' b
    (idealNormalRepresentation A σ l t U) (idealNormalRepresentation_span A σ l t U) U
    (idealNormalRepresentation_basis A σ l t U)
    (idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U'
      (idealNormalFeedbackColumns A K l t l' t' x)) j
  have hc := congrArg (fun v : P' => (b').repr v i) h
  simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul] at hc
  change (b').repr (idealNormalFeedbackLinearMap A p I K hKI σ D l t l' t' U U' x (b j)) i = _ at hc
  calc
    _ = _ := hc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc'
      rw [idealNormalFeedback_representation_column A p I K hKI σ D T l t l' t' hσ hD,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      ac_rfl

end VasiuICM
