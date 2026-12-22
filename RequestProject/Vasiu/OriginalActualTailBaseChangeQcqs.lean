import RequestProject.Vasiu.OriginalActualTailBaseChangeLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual qcqs hypotheses and the fixed-base structural maps of the
coefficient tower, derived from the given qcqs scheme morphism. -/
/- Actual original index tail adaptation. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}
  {X : Scheme} (p : X ⟶ Spec (.of (actualStageRing O b)))

instance actualTailBaseChangeDiagram_compact [QuasiCompact p]
    (i : (Under b)ᵒᵖ) :
    CompactSpace ((actualTailBaseChangeDiagram p).obj i) := by
  change CompactSpace (pullback p ((actualTailSpecStructure O b).app i) : Scheme)
  infer_instance

instance actualTailBaseChangeDiagram_quasiSeparated [QuasiSeparated p]
    (i : (Under b)ᵒᵖ) :
    QuasiSeparatedSpace ((actualTailBaseChangeDiagram p).obj i) := by
  change QuasiSeparatedSpace (pullback p ((actualTailSpecStructure O b).app i) : Scheme)
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd p ((actualTailSpecStructure O b).app i))

def actualTailBaseChangeToFixedBase :
    actualTailBaseChangeDiagram (O := O) (b := b) p ⟶
      (Functor.const (Under b)ᵒᵖ).obj (Spec (.of (actualStageRing O b))) where
  app i := pullback.fst _ _ ≫ p
  naturality {i j} h := by
    change actualTailBaseChangeTransition p h ≫ (pullback.fst _ _ ≫ p) =
      (pullback.fst _ _ ≫ p) ≫ 𝟙 _
    rw [Category.comp_id,← Category.assoc,actualTailBaseChangeTransition_fst]

theorem actualTailBaseChangeCone_toFixedBase :
    (actualTailBaseChangeCone (O := O) (b := b) p).π ≫ actualTailBaseChangeToFixedBase p =
      (Functor.const (Under b)ᵒᵖ).map
        (pullback.fst p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ≫ p) := by
  ext i
  change actualTailBaseChangeProjection p i ≫ (pullback.fst _ _ ≫ p) =
    pullback.fst p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ≫ p
  rw [← Category.assoc,actualTailBaseChangeProjection_fst]

end VasiuICM
#print axioms VasiuICM.actualTailBaseChangeDiagram_quasiSeparated
#print axioms VasiuICM.actualTailBaseChangeCone_toFixedBase
