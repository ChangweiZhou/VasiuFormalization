import RequestProject.Reuse.IdealNormalOriginalWindowCertificates

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (l : Type*) (t : Type*)

example :
    ∀ hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t)),
      originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP = idealNormalQuotientModule A I l t :=
  idealNormal_originalQuotientModule_eq A I l t

variable [Fintype l] [Fintype t]
  (σ : A →+* A) (δ : I →ₛₗ[σ] A) (θ : A)
  (hθ : ∀ a : I, σ (a : A) = θ * δ a)
  (a0 : I) (ha0 : δ a0 = 1)

example :
    ∀ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      Module.Finite A ((l → A) × (t → A)) ∧ Module.Free A ((l → A) × (t → A)) ∧ Module.Projective A ((l → A) × (t → A)) ∧
      ∃ hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t)),
      letI := originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP
      Module.Finite (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      Module.Free (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      Module.Projective (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      (∀ (a : I) (v : ((l → A) × (t → A))) (q : (LinearMap.range (idealNormalInclusion A I l t))), (q : ((l → A) × (t → A))) = (a : A) • v →
        idealNormalSubmoduleDivided A I σ δ l t U q =
          δ a • idealNormalFrobenius A σ θ l t U v) ∧
      Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ δ l t U)) = ⊤ :=
  idealNormal_originalWindow_certificates A I l t σ δ θ hθ a0 ha0

end VasiuICM
