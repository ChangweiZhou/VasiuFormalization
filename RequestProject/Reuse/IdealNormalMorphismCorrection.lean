import RequestProject.Reuse.IdealNormalRepresentationCorrection
import RequestProject.Reuse.IdealNormalGivenRepresentationSpan

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
  (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalMorphism_exists_correction
    (F1 : I →ₛₗ[σ] A) (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤)
    (Q' K : Submodule A N) (hIQ : ∀ (a : I) (v : N), (a : A) • v ∈ Q')
    (D' : Q' →ₛₗ[σ] N) (F' : N →ₛₗ[σ] N)
    (hact' : ∀ (a : I) (v : N), D' ⟨(a : A) • v,hIQ a v⟩ = F1 a • F' v)
    (hKD : K ≤ (LinearMap.ker D').map Q'.subtype) (hKF : K ≤ LinearMap.ker F')
    (e : I) (he : F1 e = 1)
    (f0 : P →ₗ[A] N) (fq0 : Q →ₗ[A] Q') (hf0 : ∀ q : Q, (fq0 q : N) = f0 (q : P))
    (hη : ∀ v : P, (idealNormalTargetRepresentation A I σ l t N (D'.comp fq0) (F'.comp f0) -
      f0.comp (idealNormalGivenRepresentation A I σ l t D F)) v ∈ K) :
    ∃ (f : P →ₗ[A] N) (fq : Q →ₗ[A] Q'),
      (∀ q : Q, (fq q : N) = f (q : P)) ∧
      f.comp D = D'.comp fq ∧ f.comp F = F'.comp f ∧ ∀ v : P, f v - f0 v ∈ K := by
  obtain ⟨f,fq,hf,hr,hk⟩ := idealNormalRepresentation_exists_correction A I σ l t N
    (idealNormalGivenRepresentation A I σ l t D F)
    (idealNormalGivenRepresentation_span A I σ l t F1 D F hact hD)
    Q' K D' F' hKD hKF f0 fq0 hf0 hη
  have hc := idealNormalMorphism_representation_criterion A I σ l t N F1 D F hact Q' hIQ D' F' hact' f fq hf e he hr
  exact ⟨f,fq,hf,hc.1,hc.2,hk⟩

end VasiuICM
