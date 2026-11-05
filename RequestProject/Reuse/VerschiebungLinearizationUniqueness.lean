import RequestProject.Reuse.ScalarExtensionLinearization
noncomputable section
namespace VasiuICM
universe uW uP uP₂
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (Q : Submodule W P) (D : Q →ₛₗ[σ] P)
  (hD : Submodule.span W (Set.range D) = ⊤)

include hD in
theorem verschiebungLinearization_unique :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V₁ V₂ : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ q : Q, V₁ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (∀ q : Q, V₂ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) → V₁ = V₂ := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  intro V₁ V₂ h₁ h₂
  apply LinearMap.ext_on_range hD
  intro q
  exact (h₁ q).trans (h₂ q).symm

variable (P₂ : Type uP₂) [AddCommGroup P₂] [Module W P₂]
  (Q₂ : Submodule W P₂) (D₂ : Q₂ →ₛₗ[σ] P₂)
  (a : P →ₗ[W] P₂) (aQ : Q →ₗ[W] Q₂)
  (hQ : ∀ q : Q, (aQ q : P₂) = a (q : P))
  (haD : ∀ q : Q, a (D q) = D₂ (aQ q))

include hD hQ haD in
theorem verschiebungLinearization_natural :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P₂
    letI := ringHomTensorTargetModule W W σ P₂
    ∀ (V₁ : P →ₗ[W] ringHomTensorCarrier W W σ P)
      (V₂ : P₂ →ₗ[W] ringHomTensorCarrier W W σ P₂),
      (∀ q : Q, V₁ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (∀ q : Q₂, V₂ (D₂ q) = ringHomTensorTmul W W σ P₂ 1 (q : P₂)) →
      (ringHomTensorMap W W σ P P₂ a).comp V₁ = V₂.comp a := by
  letI := ringHomTensorAddCommGroup W W σ P
  letI := ringHomTensorTargetModule W W σ P
  letI := ringHomTensorAddCommGroup W W σ P₂
  letI := ringHomTensorTargetModule W W σ P₂
  intro V₁ V₂ h₁ h₂
  apply LinearMap.ext_on_range hD
  intro q
  change ringHomTensorMap W W σ P P₂ a (V₁ (D q)) = V₂ (a (D q))
  rw [h₁, haD, h₂, ringHomTensorMap_tmul, hQ]

end VasiuICM
set_option pp.universes true
#check @VasiuICM.verschiebungLinearization_unique
#print axioms VasiuICM.verschiebungLinearization_unique
#check @VasiuICM.verschiebungLinearization_natural
#print axioms VasiuICM.verschiebungLinearization_natural
