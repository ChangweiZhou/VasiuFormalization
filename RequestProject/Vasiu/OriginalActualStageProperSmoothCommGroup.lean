import RequestProject.Vasiu.OriginalActualTailCommGroup
import RequestProject.Vasiu.OriginalActualStageProperSmoothSchemeModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-stage group construction. Proper smooth commutative group scheme at an original
stage above i. Geometric connectedness is deliberately NOT asserted. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

/-- Both refinements are actual original indices; properness and smoothness
are inherited along the literal stage base change. -/
theorem exists_originalActualStage_properSmoothCommGroup
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) :
    ∃ k : ThreeDivisibleUnitDrinfeldLevel R, i ≤ k ∧
      ∃ G : CommGroupSchemeOver (Spec (.of (actualStageRing R k))),
      ∃ e : pullback G.hom (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R k))) ≅ A.carrier,
        IsProper G.hom ∧ Smooth G.hom ∧ e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨b,hib,X0,p0,e,hproper,hsmooth,hfp,hqc,hqs,he⟩ :=
    exists_originalActualStage_properSmoothSchemeModel R i A
  letI := hproper
  letI := hsmooth
  letI := hfp
  letI := hqc
  letI := hqs
  obtain ⟨j,⟨O⟩⟩ := A.exists_original_common_actualTail_operations p0 e he
  refine ⟨j.unop.right,hib.trans (leOfHom j.unop.hom),O.actualTailCommGroup,
    O.actualTailCommGroupFullIso,O.actualTailCommGroup_isProper,
    O.actualTailCommGroup_smooth,O.actualTailCommGroupFullIso_over⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_originalActualStage_properSmoothCommGroup
