import RequestProject.Reuse.IdealNormalIdealEnlargement
import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import Mathlib.Algebra.Module.Projective

noncomputable section
namespace VasiuICM
universe uA uL uT
variable (A : Type uA) [CommRing A] (I : Ideal A) (l : Type uL) (t : Type uT)

theorem idealNormal_originalQuotientModule_eq :
    ∀ hIP : I • (⊤ : Submodule A ((l → A) × (t → A))) ≤ (LinearMap.range (idealNormalInclusion A I l t)),
      originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP = idealNormalQuotientModule A I l t := by
  intro hIP
  rfl

variable [Fintype l] [Fintype t]
  (σ : A →+* A) (δ : I →ₛₗ[σ] A) (θ : A)
  (hθ : ∀ a : I, σ (a : A) = θ * δ a)
  (a0 : I) (ha0 : δ a0 = 1)

include hθ ha0

theorem idealNormal_originalWindow_certificates :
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
      Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ δ l t U)) = ⊤ := by
  intro U
  let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
  have hfinite : Module.Finite A ((l → A) × (t → A)) := Module.Finite.of_basis b
  have hfree : Module.Free A ((l → A) × (t → A)) := Module.Free.of_basis b
  letI : Module.Free A ((l → A) × (t → A)) := hfree
  have hprojective : Module.Projective A ((l → A) × (t → A)) := inferInstance
  let hIP := idealNormal_ideal_smul_top_le A I l t
  refine ⟨hfinite, hfree, hprojective, hIP, ?_⟩
  letI := originalSubmoduleQuotientModule A ((l → A) × (t → A)) I (LinearMap.range (idealNormalInclusion A I l t)) hIP
  have hquot : Module.Finite (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) ∧
      Module.Free (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) :=
    idealNormalQuotient_finite_free A I l t
  letI : Module.Free (A ⧸ I) (((l → A) × (t → A)) ⧸ (LinearMap.range (idealNormalInclusion A I l t))) := hquot.2
  refine ⟨hquot.1, hquot.2, inferInstance, ?_, ?_⟩
  · intro a v q hq
    have heq : q = idealNormalSubmoduleScalarElement A I l t a v := by
      apply Subtype.ext
      exact hq
    exact (congrArg (idealNormalSubmoduleDivided A I σ δ l t U) heq).trans
      (idealNormalSubmoduleDivided_ideal_action A I σ δ θ l t hθ U a v)
  · exact idealNormalSubmoduleDivided_span A I σ δ l t a0 ha0 U

end VasiuICM
