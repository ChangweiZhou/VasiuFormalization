import RequestProject.Vasiu.OriginalActualTailBaseChangeLimit
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc
import Mathlib.AlgebraicGeometry.Morphisms.Flat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual full-to-tail projections are epimorphisms because they are flat
and surjective. No use of point-surjectivity alone or a pullback leg as mono. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O0 : Type} [CommRing O0] {b : ThreeDivisibleUnitDrinfeldLevel O0}

theorem actualTailSpecCone_fpqc (j : (Under b)ᵒᵖ) :
    Flat ((actualTailSpecCone O0 b).π.app j) ∧
      Surjective ((actualTailSpecCone O0 b).π.app j) ∧
        QuasiCompact ((actualTailSpecCone O0 b).π.app j) := by
  change Flat (originalPrescribedDrinfeldLimitProjection O0 j.unop.right) ∧
    Surjective (originalPrescribedDrinfeldLimitProjection O0 j.unop.right) ∧
      QuasiCompact (originalPrescribedDrinfeldLimitProjection O0 j.unop.right)
  exact originalPrescribedLimitProjection_fpqc O0 j.unop.right

theorem actualTailBaseChangeProjection_fpqc
    {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
    (j : (Under b)ᵒᵖ) :
    Flat (actualTailBaseChangeProjection p0 j) ∧
      Surjective (actualTailBaseChangeProjection p0 j) ∧
        QuasiCompact (actualTailBaseChangeProjection p0 j) := by
  have H := (actualTailBaseChangeProjection_isPullback p0 j).flip
  have h := actualTailSpecCone_fpqc (O0 := O0) (b := b) j
  exact ⟨MorphismProperty.of_isPullback (P := @Flat) H h.1,
    MorphismProperty.of_isPullback (P := @Surjective) H h.2.1,
    MorphismProperty.of_isPullback (P := @QuasiCompact) H h.2.2⟩

theorem actualTailBaseChangeProjection_epi
    {X0 : Scheme} (p0 : X0 ⟶ Spec (.of (actualStageRing O0 b)))
    (j : (Under b)ᵒᵖ) : Epi (actualTailBaseChangeProjection p0 j) := by
  have h := actualTailBaseChangeProjection_fpqc p0 j
  letI : Flat (actualTailBaseChangeProjection p0 j) := h.1
  letI : Surjective (actualTailBaseChangeProjection p0 j) := h.2.1
  exact Flat.epi_of_flat_of_surjective _

end VasiuICM
#print axioms VasiuICM.actualTailBaseChangeProjection_fpqc
#print axioms VasiuICM.actualTailBaseChangeProjection_epi
