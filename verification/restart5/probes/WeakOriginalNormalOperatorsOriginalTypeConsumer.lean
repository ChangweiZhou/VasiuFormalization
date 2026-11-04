import RequestProject.Reuse.WeakOriginalNormalOperators

noncomputable section
namespace VasiuICM
variable (A : Type*) (P : Type*) [CommRing A] [IsLocalRing A]
  [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
  (I : Ideal A) (hI : I ≤ Ring.jacobson A)
  (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)
include hI

example
    (σ : A →+* A) (δ : I →ₛₗ[σ] A) (θ : A)
    (hθ : ∀ a : I, σ (a:A) = θ * δ a) (a0 : I) (ha0 : δ a0 = 1)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ θ (Fin r) (Fin s) U v) = F (e v)) := by
  exact weakOriginalWindow_exists_normalOperators A P I hI Q hIP σ δ θ hθ a0 ha0 D F hact hD

end VasiuICM
