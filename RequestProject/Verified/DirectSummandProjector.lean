import Mathlib.LinearAlgebra.Projection

/-!
# Direct-summand projectors for Proposition `prop:lie-recovery`

This file formalizes the first pure-module assertion in the first algebraic
paragraph of Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`: an integral direct-sum decomposition
`E = 𝔤_R ⊕ C` canonically supplies the projector `π₀` onto `𝔤_R`.
-/

universe uR uE

/-- **Direct-summand input from Proposition `prop:lie-recovery`.**  This packages
exactly the decomposition `E = 𝔤_R ⊕ C`; the projector is deliberately derived,
not stored. -/
structure DirectSummandData (R : Type uR) (E : Type uE) [CommRing R]
    [AddCommGroup E] [Module R E] where
  summand : Submodule R E
  complement : Submodule R E
  isCompl : IsCompl summand complement

namespace DirectSummandData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (D : DirectSummandData R E)

/-- **Decomposition used for `π₀` in Proposition `prop:lie-recovery`.**  It is
the canonical coordinate equivalence `E ≃ 𝔤_R × C`. -/
noncomputable def decomposition : E ≃ₗ[R] D.summand × D.complement :=
  (D.summand.prodEquivOfIsCompl D.complement D.isCompl).symm

/-- **Summand-valued projection used for `π₀` in Proposition
`prop:lie-recovery`.** -/
noncomputable def summandProjection : E →ₗ[R] D.summand :=
  D.summand.projectionOnto D.complement D.isCompl

/-- **Integral projector `π₀` from Proposition `prop:lie-recovery`.**  This is
the composite `E → 𝔤_R → E`. -/
noncomputable def projector : E →ₗ[R] E :=
  D.summand.subtype.comp D.summandProjection

/-- **Projector formula on `𝔤_R` in Proposition `prop:lie-recovery`.** -/
@[simp] theorem projector_apply_summand (x : D.summand) : D.projector x = x := by
  simp [projector, summandProjection]

/-- **Projector formula on the complement `C` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem projector_apply_complement (x : D.complement) : D.projector x = 0 := by
  simp [projector, summandProjection]

/-- **Idempotence `π₀² = π₀` from Proposition `prop:lie-recovery`.** -/
theorem projector_idempotent : D.projector.comp D.projector = D.projector := by
  ext x
  simp [projector, summandProjection]

/-- **Image formula `im(π₀) = 𝔤_R` from Proposition
`prop:lie-recovery`.** -/
@[simp] theorem range_projector : LinearMap.range D.projector = D.summand := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (D.summandProjection y : E) ∈ D.summand
    exact Submodule.coe_mem _
  · intro hx
    exact ⟨x, by simpa using! D.projector_apply_summand ⟨x, hx⟩⟩

/-- **Kernel formula `ker(π₀) = C` from Proposition
`prop:lie-recovery`.** -/
@[simp] theorem ker_projector : LinearMap.ker D.projector = D.complement := by
  ext x
  simp [projector, summandProjection]

/-- **Fixed-point characterization of `𝔤_R` for `π₀` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem projector_eq_self_iff (x : E) : D.projector x = x ↔ x ∈ D.summand := by
  simpa [projector, summandProjection] using! Submodule.projection_eq_self_iff D.isCompl x

/-- **Zero characterization of `C` for `π₀` in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem projector_eq_zero_iff (x : E) : D.projector x = 0 ↔ x ∈ D.complement := by
  simpa [projector, summandProjection] using! Submodule.projection_apply_eq_zero_iff D.isCompl (x := x)

end DirectSummandData

noncomputable section

namespace DirectSummandProjectorUniverseRegression

/-- Unequal-universe regression for the projector construction corresponding to
`π₀` in Proposition `prop:lie-recovery`. -/
example {R : Type uR} {E : Type uE} [CommRing R] [AddCommGroup E] [Module R E]
    (D : DirectSummandData R E) : E →ₗ[R] E := D.projector

/-- Unequal-universe regression for the decomposition underlying `π₀` in
Proposition `prop:lie-recovery`. -/
example {R : Type uR} {E : Type uE} [CommRing R] [AddCommGroup E] [Module R E]
    (D : DirectSummandData R E) : E ≃ₗ[R] D.summand × D.complement := D.decomposition

end DirectSummandProjectorUniverseRegression
