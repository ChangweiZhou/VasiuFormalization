import RequestProject.Reuse.VerschiebungLinearizationUniqueness
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uW uP uP₂
variable (W : Type uW) [CommRing W] (σ : W →+* W)
  (P : Type uP) [AddCommGroup P] [Module W P]
  (Q : Submodule W P) (D : Q →ₛₗ[σ] P)
  (hD : Submodule.span W (Set.range D) = ⊤)

include hD in
def consume_verschiebungLinearization_unique :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    ∀ (V₁ V₂ : P →ₗ[W] ringHomTensorCarrier W W σ P),
      (∀ q : Q, V₁ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (∀ q : Q, V₂ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) → V₁ = V₂ := verschiebungLinearization_unique W σ P Q D hD

variable (P₂ : Type uP₂) [AddCommGroup P₂] [Module W P₂]
  (Q₂ : Submodule W P₂) (D₂ : Q₂ →ₛₗ[σ] P₂)
  (a : P →ₗ[W] P₂) (aQ : Q →ₗ[W] Q₂)
  (hQ : ∀ q : Q, (aQ q : P₂) = a (q : P))
  (haD : ∀ q : Q, a (D q) = D₂ (aQ q))

include hD hQ haD in
def consume_verschiebungLinearization_natural :
    letI := ringHomTensorAddCommGroup W W σ P
    letI := ringHomTensorTargetModule W W σ P
    letI := ringHomTensorAddCommGroup W W σ P₂
    letI := ringHomTensorTargetModule W W σ P₂
    ∀ (V₁ : P →ₗ[W] ringHomTensorCarrier W W σ P)
      (V₂ : P₂ →ₗ[W] ringHomTensorCarrier W W σ P₂),
      (∀ q : Q, V₁ (D q) = ringHomTensorTmul W W σ P 1 (q : P)) →
      (∀ q : Q₂, V₂ (D₂ q) = ringHomTensorTmul W W σ P₂ 1 (q : P₂)) →
      (ringHomTensorMap W W σ P P₂ a).comp V₁ = V₂.comp a := verschiebungLinearization_natural W σ P Q D hD P₂ Q₂ D₂ a aQ hQ haD

end VasiuICM
