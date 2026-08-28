import RequestProject.Verified.DirectSummandProjector
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Restriction, extension, and dual projectors

This file formalizes the dual-module algebra in the first paragraph of
Proposition `prop:lie-recovery` of `Vasiu_integral_models_streamlined.tex`.
Functionals on `𝔤_R` are extended to `E` by the direct-summand projection, with
no finite-generation or reflexivity assumption on `E`.
-/

universe uR uE

namespace DirectSummandData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (D : DirectSummandData R E)

/-- **Restriction to `𝔤_R` in Proposition `prop:lie-recovery`.**  An ambient
functional is precomposed with the inclusion `𝔤_R ↪ E`. -/
noncomputable def restrictFunctional :
    Module.Dual R E →ₗ[R] Module.Dual R D.summand :=
  D.summand.subtype.dualMap

/-- **Extension by zero on `C` in Proposition `prop:lie-recovery`.**  A
functional on `𝔤_R` is precomposed with `E → 𝔤_R`. -/
noncomputable def extendFunctional :
    Module.Dual R D.summand →ₗ[R] Module.Dual R E :=
  D.summandProjection.dualMap

/-- **Application formula for restriction to `𝔤_R` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem restrictFunctional_apply (f : Module.Dual R E) (x : D.summand) :
    D.restrictFunctional f x = f x := by
  rfl

/-- **Application formula for extension by zero on `C` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem extendFunctional_apply (f : Module.Dual R D.summand) (x : E) :
    D.extendFunctional f x = f (D.summandProjection x) := by
  rfl

/-- **Restriction after extension is the identity on `𝔤_R*`, as used for `B*`
and `B` in Proposition `prop:lie-recovery`.** -/
theorem restrict_extend :
    D.restrictFunctional.comp D.extendFunctional = LinearMap.id := by
  ext f x
  simp [restrictFunctional, extendFunctional]
  unfold summandProjection
  rw [Submodule.linearProjOfIsCompl_apply_left]

/-- **Dual projector from Proposition `prop:lie-recovery`.**  This is
`extension ∘ restriction`, requiring no identification of `E` with its bidual. -/
noncomputable def dualProjector : Module.Dual R E →ₗ[R] Module.Dual R E :=
  D.extendFunctional.comp D.restrictFunctional

/-- **The dual projector `π₀^∨` in Proposition `prop:lie-recovery` is
literally the contravariant dual map of the ambient projector `π₀`.** -/
theorem dualProjector_eq_projector_dualMap :
    D.dualProjector = D.projector.dualMap := by
  unfold dualProjector extendFunctional restrictFunctional projector
  rw [LinearMap.dualMap_comp_dualMap]

/-- **Idempotence of the dual projector in Proposition
`prop:lie-recovery`.** -/
theorem dualProjector_idempotent :
    D.dualProjector.comp D.dualProjector = D.dualProjector := by
  unfold dualProjector
  show D.extendFunctional ∘ₗ D.restrictFunctional ∘ₗ D.extendFunctional ∘ₗ D.restrictFunctional = D.extendFunctional ∘ₗ D.restrictFunctional
  rw [show D.extendFunctional ∘ₗ D.restrictFunctional ∘ₗ D.extendFunctional ∘ₗ D.restrictFunctional =
      D.extendFunctional ∘ₗ (D.restrictFunctional ∘ₗ (D.extendFunctional ∘ₗ D.restrictFunctional)) by rfl]
  rw [show D.restrictFunctional ∘ₗ (D.extendFunctional ∘ₗ D.restrictFunctional) =
      (D.restrictFunctional ∘ₗ D.extendFunctional) ∘ₗ D.restrictFunctional by rfl]
  rw [restrict_extend]
  simp

/-- **The dual projector has exactly the extended functionals as its range,
matching the dual summand in Proposition `prop:lie-recovery`.** -/
theorem range_dualProjector :
    LinearMap.range D.dualProjector = LinearMap.range D.extendFunctional := by
  apply le_antisymm
  · exact LinearMap.range_comp_le_range _ _
  · rintro _ ⟨f, rfl⟩
    refine ⟨D.extendFunctional f, ?_⟩
    rw [show D.dualProjector (D.extendFunctional f) =
      D.extendFunctional ((D.restrictFunctional.comp D.extendFunctional) f) by rfl,
      D.restrict_extend]
    rfl

/-- **The dual projector fixes every functional extended from `𝔤_R*`, as used
in Proposition `prop:lie-recovery`.** -/
@[simp] theorem dualProjector_apply_extend (f : Module.Dual R D.summand) :
    D.dualProjector (D.extendFunctional f) = D.extendFunctional f := by
  rw [show D.dualProjector (D.extendFunctional f) =
    D.extendFunctional ((D.restrictFunctional.comp D.extendFunctional) f) by rfl,
    D.restrict_extend]
  rfl

end DirectSummandData
