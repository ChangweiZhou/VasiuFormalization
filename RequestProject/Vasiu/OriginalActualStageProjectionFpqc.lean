import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtaleTower
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Faithfully flat and quasi-compact projections from the SAME original
full ring-colimit scheme to each SAME original stage. Produced from the
existing genuine finite-etale tower, not assumed for descent. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedLimitProjection_fpqc
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Flat (originalPrescribedDrinfeldLimitProjection R i) ∧
    Surjective (originalPrescribedDrinfeldLimitProjection R i) ∧
    QuasiCompact (originalPrescribedDrinfeldLimitProjection R i) := by
  let T := originalPrescribedFiniteEtaleTower R
  let e := originalPrescribedFiniteEtaleTowerDiagramIso R
  let c := (Cones.postcompose e.inv).obj (originalPrescribedDrinfeldLimitCone R)
  have hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv e (originalPrescribedDrinfeldLimitCone R)).symm
      (originalPrescribedDrinfeldLimitCone_isLimit R)
  letI (j : T.Level) : IsAffine (T.obj j) := by
    change IsAffine (Spec (CommRingCat.of
      (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier))
    infer_instance
  have hπ : c.π.app (op i) = originalPrescribedDrinfeldLimitProjection R i := by
    change originalPrescribedDrinfeldLimitProjection R i ≫ 𝟙 _ = _
    exact Category.comp_id _
  have h := T.flat_and_surjective_π hc i
  rw [hπ] at h
  refine ⟨h.1,h.2,?_⟩
  change QuasiCompact (Spec.map (colimit.ι (originalPrescribedDrinfeldRingDiagram R) i))
  infer_instance

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitProjection_fpqc
