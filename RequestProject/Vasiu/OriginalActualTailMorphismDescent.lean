import RequestProject.Vasiu.OriginalActualTailBaseChangeQcqs

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-tail descent. Scheme-Hom descent to an actual original stage,
using the proved literal pullback limit, not an FG-subalgebra surrogate. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}

theorem exists_actualTail_stage_morphism
    {X Y : Scheme} (p : X ⟶ Spec (.of (actualStageRing O b)))
    (q : Y ⟶ Spec (.of (actualStageRing O b)))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (a : pullback p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ⟶ Y)
    (ha : a ≫ q = pullback.fst _ _ ≫ p) :
    ∃ j : (Under b)ᵒᵖ, ∃ aE : actualTailBaseChangeObj p j ⟶ Y,
      actualTailBaseChangeProjection p j ≫ aE = a ∧
      aE ≫ q = pullback.fst _ _ ≫ p := by
  exact Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (actualTailBaseChangeDiagram (O := O) (b := b) p) (actualTailBaseChangeToFixedBase p) q
    (actualTailBaseChangeCone p) (actualTailBaseChangeConeIsLimit p) a
    (by simpa only [ha] using! actualTailBaseChangeCone_toFixedBase (O := O) (b := b) p)

/-- Canonical lift to the base-changed TARGET as well, retaining both legs.
The first theorem is the fixed-target format used to descend operations. -/
theorem exists_actualTail_stage_morphism_over
    {X Y : Scheme} (p : X ⟶ Spec (.of (actualStageRing O b)))
    (q : Y ⟶ Spec (.of (actualStageRing O b)))
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation q]
    (a : pullback p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ⟶ Y)
    (ha : a ≫ q = pullback.fst _ _ ≫ p) :
    ∃ j : (Under b)ᵒᵖ, ∃ aj : actualTailBaseChangeObj p j ⟶ actualTailBaseChangeObj q j,
      actualTailBaseChangeProjection p j ≫ aj ≫ pullback.fst _ _ = a ∧
      aj ≫ pullback.snd _ _ = pullback.snd _ _ := by
  obtain ⟨j,g,hg,hq⟩ := exists_actualTail_stage_morphism p q a ha
  let aj := pullback.lift g (pullback.snd _ _) (hq.trans pullback.condition)
  refine ⟨j,aj,?_,?_⟩
  · simpa only [aj,pullback.lift_fst,Category.assoc] using! hg
  · exact pullback.lift_snd ..
end VasiuICM
#print axioms VasiuICM.exists_actualTail_stage_morphism
#print axioms VasiuICM.exists_actualTail_stage_morphism_over
