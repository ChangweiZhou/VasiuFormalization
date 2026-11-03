import RequestProject.Reuse.PrincipalNormalFrobeniusRelations

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A) (σ : A →+* A)

/-- Operators on the fixed principal normal decomposition. No classification assertion. -/
structure PrincipalNormalOperators where
  frobenius : (L × T) →ₛₗ[σ] (L × T)
  divided : LinearMap.range (principalNormalMap A L T E) →ₛₗ[σ] (L × T)
  ideal_action : ∀ b z, divided (principalNormalIdealSMul A L T E b z) = σ b • frobenius z
  image_span : Submodule.span A (Set.range divided) = ⊤

def principalNormalOperatorsOfRepresentation (hE : IsSMulRegular T E)
    (Ψ : (L × T) →ₛₗ[σ] (L × T)) (hΨ : Submodule.span A (Set.range Ψ) = ⊤) :
    PrincipalNormalOperators A L T E σ where
  frobenius := principalNormalFrobenius A L T E σ Ψ
  divided := principalNormalDividedMap A L T E hE σ Ψ
  ideal_action := principalNormalDividedMap_ideal_smul A L T E hE σ Ψ
  image_span := principalNormalDividedMap_span A L T E hE σ Ψ hΨ

def principalNormalRepresentation (hE : IsSMulRegular T E)
    (O : PrincipalNormalOperators A L T E σ) : (L × T) →ₛₗ[σ] (L × T) :=
  O.divided.comp (principalNormalCoordinateEquiv A L T E hE).toLinearMap

theorem principalNormalRepresentation_span (hE : IsSMulRegular T E)
    (O : PrincipalNormalOperators A L T E σ) :
    Submodule.span A (Set.range (principalNormalRepresentation A L T E σ hE O)) = ⊤ := by
  have hr : Set.range (principalNormalRepresentation A L T E σ hE O) = Set.range O.divided := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩; exact ⟨principalNormalCoordinateEquiv A L T E hE w,rfl⟩
    · rintro ⟨q,rfl⟩
      refine ⟨(principalNormalCoordinateEquiv A L T E hE).symm q, ?_⟩
      change O.divided ((principalNormalCoordinateEquiv A L T E hE)
        ((principalNormalCoordinateEquiv A L T E hE).symm q)) = O.divided q
      rw [LinearEquiv.apply_symm_apply]
  rw [hr, O.image_span]

theorem principalNormalRepresentation_construct (hE : IsSMulRegular T E)
    (Ψ : (L × T) →ₛₗ[σ] (L × T)) (hΨ : Submodule.span A (Set.range Ψ) = ⊤) :
    principalNormalRepresentation A L T E σ hE
      (principalNormalOperatorsOfRepresentation A L T E σ hE Ψ hΨ) = Ψ := by
  apply LinearMap.ext
  intro z
  exact principalNormalDividedMap_coordinate A L T E hE σ Ψ z

end VasiuICM
