import RequestProject.Verified.DirectSummandProjector
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Orthogonal decomposition from a perfect restricted pairing

This file formalizes the trace-orthogonal decomposition asserted in the first
paragraph of Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.  An ambient perfect pairing and a
compatible perfect restriction to `𝔤_R` canonically produce the projection
onto `𝔤_R`; its kernel is the left orthogonal complement.
-/

universe uR uE

/-- **Perfect ambient trace pairing with perfect restriction in Proposition
`prop:lie-recovery`.**  The two equivalences are supplied, and compatibility
says that the second is literally the restriction of the first to the stated
submodule.  No complement or projector is stored. -/
structure PerfectRestrictionData (R : Type uR) (E : Type uE) [CommRing R]
    [AddCommGroup E] [Module R E] where
  summand : Submodule R E
  ambientPairing : E ≃ₗ[R] Module.Dual R E
  restrictedPairing : summand ≃ₗ[R] Module.Dual R summand
  restriction_compatibility : ∀ x : summand,
    summand.subtype.dualMap (ambientPairing x) = restrictedPairing x

namespace PerfectRestrictionData

variable {R : Type uR} {E : Type uE} [CommRing R]
  [AddCommGroup E] [Module R E] (P : PerfectRestrictionData R E)

/-- **Restriction of the ambient trace pairing to `𝔤_R` in Proposition
`prop:lie-recovery`.**  This map exists before any complement is chosen. -/
noncomputable def ambientRestriction :
    E →ₗ[R] Module.Dual R P.summand :=
  P.summand.subtype.dualMap.comp P.ambientPairing.toLinearMap

/-- **Canonical projection obtained from perfect trace restriction in
Proposition `prop:lie-recovery`.**  It restricts the ambient functional and
then applies the inverse restricted pairing. -/
noncomputable def summandProjection : E →ₗ[R] P.summand :=
  P.restrictedPairing.symm.toLinearMap.comp P.ambientRestriction

/-- **Evaluation formula for the canonical trace-restriction projection in
Proposition `prop:lie-recovery`.** -/
@[simp] theorem summandProjection_apply (x : E) :
    P.summandProjection x =
      P.restrictedPairing.symm (P.summand.subtype.dualMap (P.ambientPairing x)) :=
  rfl

/-- **The canonical projection fixes `𝔤_R`, as required in the first paragraph
of Proposition `prop:lie-recovery`.** -/
@[simp] theorem summandProjection_apply_summand (x : P.summand) :
    P.summandProjection x = x := by
  simp only [summandProjection_apply]
  rw [P.restriction_compatibility x]
  simp

/-- **Retraction identity `p ∘ inclusion = id` derived from perfect trace
restriction in Proposition `prop:lie-recovery`.** -/
theorem summandProjection_comp_subtype :
    P.summandProjection.comp P.summand.subtype = LinearMap.id := by
  ext x
  exact congrArg Subtype.val (P.summandProjection_apply_summand x)

/-- **Oriented trace-orthogonal complement in Proposition
`prop:lie-recovery`.**  This is the left orthogonal complement for the
orientation `x ↦ ambientPairing x`; symmetry is not assumed. -/
noncomputable def orthogonalComplement : Submodule R E :=
  LinearMap.ker P.summandProjection

/-- **Kernel description of the oriented trace-orthogonal complement in
Proposition `prop:lie-recovery`.** -/
theorem orthogonalComplement_eq_ker_restriction :
    P.orthogonalComplement = LinearMap.ker P.ambientRestriction := by
  ext x
  simp only [orthogonalComplement, LinearMap.mem_ker, summandProjection,
    LinearMap.comp_apply]
  constructor
  · intro h
    exact P.restrictedPairing.symm.injective (by simpa using! h)
  · intro h
    simp [h]

/-- **Pointwise characterization of the trace-orthogonal complement in
Proposition `prop:lie-recovery`.**  It is the left orthogonal complement:
`x` is orthogonal precisely when `ambientPairing x` vanishes on every element
of `𝔤_R`. -/
theorem mem_orthogonalComplement_iff (x : E) :
    x ∈ P.orthogonalComplement ↔
      ∀ y : P.summand, P.ambientPairing x y = 0 := by
  rw [P.orthogonalComplement_eq_ker_restriction]
  constructor
  · intro hx y
    have h := LinearMap.mem_ker.mp hx
    exact DFunLike.congr_fun h y
  · intro h
    rw [LinearMap.mem_ker]
    ext y
    exact h y

/-- **Trace-orthogonal direct sum in Proposition `prop:lie-recovery`.**  The
retraction identity directly makes `𝔤_R` complementary to the kernel. -/
theorem isCompl_orthogonalComplement :
    IsCompl P.summand P.orthogonalComplement := by
  exact LinearMap.isCompl_of_proj P.summandProjection_apply_summand

/-- **Derived direct-summand package in Proposition `prop:lie-recovery`.**  Its
complement is not input: it is the oriented trace-orthogonal complement. -/
noncomputable def toDirectSummandData : DirectSummandData R E where
  summand := P.summand
  complement := P.orthogonalComplement
  isCompl := P.isCompl_orthogonalComplement

/-- **The old direct-summand projection agrees with the canonical projection
constructed from perfect trace restriction in Proposition
`prop:lie-recovery`.** -/
theorem toDirectSummandData_summandProjection :
    P.toDirectSummandData.summandProjection = P.summandProjection := by
  exact LinearMap.linearProjOfIsCompl_of_proj P.summandProjection
    P.summandProjection_apply_summand

/-- **The ambient projector derived by the old operator package is the
inclusion of the canonical trace-restriction projection, as in Proposition
`prop:lie-recovery`.** -/
theorem toDirectSummandData_projector_apply (x : E) :
    P.toDirectSummandData.projector x = (P.summandProjection x : E) := by
  change ((P.toDirectSummandData.summandProjection x : P.summand) : E) = _
  rw [P.toDirectSummandData_summandProjection]
  rfl

/-- **Explicit trace-orthogonal decomposition from Proposition
`prop:lie-recovery`: `E ≃ 𝔤_R × 𝔤_R^⊥`. -/
noncomputable def orthogonal_decomposition :
    E ≃ₗ[R] P.summand × P.orthogonalComplement :=
  P.toDirectSummandData.decomposition

end PerfectRestrictionData

noncomputable section

namespace PerfectRestrictionOrthogonalUniverseRegression

/-- Unequal-universe regression for the canonical projection in Proposition
`prop:lie-recovery`. -/
example {R : Type uR} {E : Type uE} [CommRing R] [AddCommGroup E] [Module R E]
    (P : PerfectRestrictionData R E) : E →ₗ[R] P.summand := P.summandProjection

/-- Unequal-universe regression for the trace-orthogonal decomposition in
Proposition `prop:lie-recovery`. -/
example {R : Type uR} {E : Type uE} [CommRing R] [AddCommGroup E] [Module R E]
    (P : PerfectRestrictionData R E) :
    E ≃ₗ[R] P.summand × P.orthogonalComplement := P.orthogonal_decomposition

end PerfectRestrictionOrthogonalUniverseRegression
