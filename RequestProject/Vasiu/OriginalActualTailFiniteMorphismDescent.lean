import RequestProject.Vasiu.OriginalActualTailMorphismDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-tail descent. Finite families of genuine scheme maps descend at one
common actual tail object, retaining the original fixed-target readbacks. -/
set_option autoImplicit false
noncomputable section
universe v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}

theorem exists_actualTail_stage_morphism_family
    {ι : Type v} [Fintype ι] (X : ι → Scheme)
    (p : ∀ z, X z ⟶ Spec (.of (actualStageRing O b)))
    [∀ z, QuasiCompact (p z)] [∀ z, QuasiSeparated (p z)]
    {Y : Scheme} (q : Y ⟶ Spec (.of (actualStageRing O b))) [LocallyOfFinitePresentation q]
    (a : ∀ z, pullback (p z)
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ⟶ Y)
    (ha : ∀ z, a z ≫ q = pullback.fst _ _ ≫ p z) :
    ∃ j : (Under b)ᵒᵖ,
      ∃ aE : ∀ z, actualTailBaseChangeObj (p z) j ⟶ Y,
        (∀ z, actualTailBaseChangeProjection (p z) j ≫ aE z = a z) ∧
        (∀ z, aE z ≫ q = pullback.fst _ _ ≫ p z) := by
  classical
  choose k g hg hq using fun z => exists_actualTail_stage_morphism (p z) q (a z) (ha z)
  obtain ⟨j,hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  let h : ∀ z, j ⟶ k z := fun z =>
    (hj (Finset.mem_image_of_mem k (Finset.mem_univ z))).some
  refine ⟨j,(fun z => actualTailBaseChangeTransition (p z) (h z) ≫ g z),?_,?_⟩
  · intro z
    rw [← Category.assoc]
    have hw := (actualTailBaseChangeCone (O := O) (b := b) (p z)).w (h z)
    change actualTailBaseChangeProjection (p z) j ≫ actualTailBaseChangeTransition (p z) (h z) =
      actualTailBaseChangeProjection (p z) (k z) at hw
    rw [hw]
    exact hg z
  · intro z
    rw [Category.assoc,hq z,← Category.assoc]
    exact congrArg (fun w => w ≫ p z) (actualTailBaseChangeTransition_fst (p z) (h z))
end VasiuICM
#print axioms VasiuICM.exists_actualTail_stage_morphism_family
