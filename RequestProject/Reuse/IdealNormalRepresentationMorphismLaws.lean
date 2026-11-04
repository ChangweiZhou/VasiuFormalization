import RequestProject.Reuse.IdealNormalMorphismCriterion
import RequestProject.Reuse.IdealNormalGivenRepresentationReadback

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A)
  (D0 : I →ₛₗ[σ] A) (θ : A) (l t l2 t2 : Type*) [Fintype l] [Fintype t]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)

/-- Convert normal-representation compatibility to both operator laws. Generation is not
an additional premise; the scalar generator is used only to recover the Frobenius law. -/
theorem idealNormalRepresentation_morphism_laws
    (hθ : ∀ a : I, σ (a : A) = θ * D0 a)
    (e : I) (he : D0 e = 1)
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (f : P →ₗ[A] P2) (fq : Q →ₗ[A] Q2)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hrep : f.comp (idealNormalRepresentation A σ l t U) =
      idealNormalTargetRepresentation A I σ l t P2
        ((idealNormalSubmoduleDivided A I σ D0 l2 t2 U2).comp fq)
        ((idealNormalFrobenius A σ θ l2 t2 U2).comp f)) :
    f.comp (idealNormalSubmoduleDivided A I σ D0 l t U) =
      (idealNormalSubmoduleDivided A I σ D0 l2 t2 U2).comp fq ∧
    f.comp (idealNormalFrobenius A σ θ l t U) =
      (idealNormalFrobenius A σ θ l2 t2 U2).comp f := by
  have hIQ : ∀ (a : I) (v : P2), (a : A) • v ∈ Q2 :=
    fun a v => (idealNormalSubmoduleScalarElement A I l2 t2 a v).property
  have hr : f.comp (idealNormalGivenRepresentation A I σ l t
      (idealNormalSubmoduleDivided A I σ D0 l t U)
      (idealNormalFrobenius A σ θ l t U)) =
      idealNormalTargetRepresentation A I σ l t P2
        ((idealNormalSubmoduleDivided A I σ D0 l2 t2 U2).comp fq)
        ((idealNormalFrobenius A σ θ l2 t2 U2).comp f) := by
    rw [idealNormalGivenRepresentation_normal A I σ D0 θ l t U]
    exact hrep
  exact idealNormalMorphism_representation_criterion A I σ l t P2 D0
    (idealNormalSubmoduleDivided A I σ D0 l t U)
    (idealNormalFrobenius A σ θ l t U)
    (fun a v => idealNormalSubmoduleDivided_ideal_action A I σ D0 θ l t hθ U a v)
    Q2 hIQ (idealNormalSubmoduleDivided A I σ D0 l2 t2 U2)
    (idealNormalFrobenius A σ θ l2 t2 U2)
    (fun a v => idealNormalSubmoduleDivided_ideal_action A I σ D0 θ l2 t2 hθ U2 a v)
    f fq hf e he hr
end VasiuICM
