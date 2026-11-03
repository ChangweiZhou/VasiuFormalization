import RequestProject.Reuse.PrincipalNormalRepresentationInverse

noncomputable section
namespace VasiuICM
variable (A L T : Type*) [CommRing A] [AddCommGroup L] [Module A L]
  [AddCommGroup T] [Module A T] (E : A) (σ : A →+* A) (hE : IsSMulRegular T E)

def principalNormalOperatorsEquivRepresentations :
    PrincipalNormalOperators A L T E σ ≃
      {Ψ : (L × T) →ₛₗ[σ] (L × T) // Submodule.span A (Set.range Ψ) = ⊤} where
  toFun O := ⟨principalNormalRepresentation A L T E σ hE O,
    principalNormalRepresentation_span A L T E σ hE O⟩
  invFun Ψ := principalNormalOperatorsOfRepresentation A L T E σ hE Ψ.val Ψ.property
  left_inv O := principalNormalOperators_reconstruct A L T E σ hE O
  right_inv Ψ := Subtype.ext (principalNormalRepresentation_construct A L T E σ hE Ψ.val Ψ.property)

variable {ι : Type*} (b : Module.Basis ι A (L × T)) [Finite ι]

def principalNormalRepresentationsEquivLinearizations :
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    {Ψ : (L × T) →ₛₗ[σ] (L × T) // Submodule.span A (Set.range Ψ) = ⊤} ≃
      (ringHomTensorCarrier A A σ (L × T) ≃ₗ[A] (L × T)) := by
  letI := ringHomTensorAddCommGroup A A σ (L × T)
  letI := ringHomTensorTargetModule A A σ (L × T)
  refine {
    toFun := fun Ψ => ringHomTensorLinearizationEquiv A σ (L × T) b Ψ.val Ψ.property
    invFun := fun e => ⟨ringHomTensorSemilinear A A σ (L × T) (L × T) e.toLinearMap,
      ringHomTensorSemilinear_span A A σ (L × T) (L × T) e⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro Ψ
    apply Subtype.ext
    exact ringHomTensorSemilinear_linearization A A σ (L × T) (L × T) Ψ.val
  · intro e
    apply LinearEquiv.toLinearMap_injective
    exact ringHomTensorLinearization_semilinear A A σ (L × T) (L × T) e.toLinearMap

def principalNormalOperatorsEquivLinearizations :
    letI := ringHomTensorAddCommGroup A A σ (L × T)
    letI := ringHomTensorTargetModule A A σ (L × T)
    PrincipalNormalOperators A L T E σ ≃
      (ringHomTensorCarrier A A σ (L × T) ≃ₗ[A] (L × T)) :=
  (principalNormalOperatorsEquivRepresentations A L T E σ hE).trans
    (principalNormalRepresentationsEquivLinearizations A L T σ b)

end VasiuICM
