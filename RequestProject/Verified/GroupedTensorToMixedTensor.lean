import RequestProject.Verified.TensorPowerTwoEquiv
import RequestProject.Verified.MixedTensorConventions

/-!
# Grouped four-factor tensors as mixed tensors of bidegree (2,2)

This is the final generic carrier conversion required for the three tensors in
§3.2 of `Vasiu_integral_models_streamlined.tex`: two primal and two dual
ordinary factors become the project's mixed-tensor component.
-/

open TensorProduct
open VasiuICM

universe uR uM

variable (R : Type uR) (M : Type uM)
variable [CommRing R] [AddCommGroup M] [Module R M]

/-- **Canonical grouped degree-`(2,2)` carrier for §3.2.**  It applies the
basis-free binary/tensor-power equivalence separately to the two primal and two
dual factors. -/
noncomputable def groupedTensorToMixedTensorEquiv :
    TensorProduct R (TensorProduct R M M)
      (TensorProduct R (Module.Dual R M) (Module.Dual R M)) ≃ₗ[R]
      MixedTensorComponent R M 2 2 :=
  TensorProduct.congr (tensorProductToTensorPowerTwoEquiv R M)
    (tensorProductToTensorPowerTwoEquiv_dual R M)

/-- **Four-pure-factor formula for the grouped carrier in §3.2.** -/
@[simp] theorem groupedTensorToMixedTensorEquiv_tmul
    (m₀ m₁ : M) (f₀ f₁ : Module.Dual R M) :
    groupedTensorToMixedTensorEquiv R M
      ((m₀ ⊗ₜ[R] m₁) ⊗ₜ[R] (f₀ ⊗ₜ[R] f₁)) =
      (PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases m₀ (fun _ => m₁) i)) ⊗ₜ[R]
      (PiTensorProduct.tprod R (fun i : Fin 2 => Fin.cases f₀ (fun _ => f₁) i)) := by
  simp [groupedTensorToMixedTensorEquiv, tensorProductToTensorPowerTwoEquiv_dual]
