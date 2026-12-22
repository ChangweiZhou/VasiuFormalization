import RequestProject.Vasiu.OriginalActualTailSpec

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual coefficient inverse system of a fixed scheme model. Every
object is a literal pullback and every transition retains both projections. -/
/- Actual original index tail adaptation. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}
  {X : Scheme} (p : X ⟶ Spec (.of (actualStageRing O b)))

abbrev actualTailBaseChangeObj (i : (Under b)ᵒᵖ) : Scheme :=
  pullback p ((actualTailSpecStructure O b).app i)

theorem actualTailSpecStructure_naturality {i j : (Under b)ᵒᵖ}
    (h : i ⟶ j) :
    (actualTailSpecDiagram O b).map h ≫ (actualTailSpecStructure O b).app j =
      (actualTailSpecStructure O b).app i := by
  simpa only [Functor.const_obj_map,Category.comp_id] using!
    (actualTailSpecStructure O b).naturality h

def actualTailBaseChangeTransition {i j : (Under b)ᵒᵖ}
    (h : i ⟶ j) : actualTailBaseChangeObj p i ⟶ actualTailBaseChangeObj p j :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (actualTailSpecDiagram O b).map h) (by
      rw [Category.assoc,actualTailSpecStructure_naturality]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem actualTailBaseChangeTransition_fst {i j : (Under b)ᵒᵖ}
    (h : i ⟶ j) :
    actualTailBaseChangeTransition p h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem actualTailBaseChangeTransition_snd {i j : (Under b)ᵒᵖ}
    (h : i ⟶ j) :
    actualTailBaseChangeTransition p h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (actualTailSpecDiagram O b).map h :=
  pullback.lift_snd ..

def actualTailBaseChangeDiagram : (Under b)ᵒᵖ ⥤ Scheme where
  obj := actualTailBaseChangeObj p
  map := fun h => actualTailBaseChangeTransition p h
  map_id i := by
    apply pullback.hom_ext <;> simp
  map_comp h k := by
    apply pullback.hom_ext <;> simp [Category.assoc]

def actualTailBaseChangeStructure :
    actualTailBaseChangeDiagram (O := O) (b := b) p ⟶ actualTailSpecDiagram O b where
  app i := pullback.snd _ _
  naturality {i j} h := actualTailBaseChangeTransition_snd p h

theorem actualTailBaseChangeTransition_isPullback
    {i j : (Under b)ᵒᵖ} (h : i ⟶ j) :
    IsPullback (actualTailBaseChangeTransition p h) (pullback.snd _ _)
      (pullback.snd _ _) ((actualTailSpecDiagram O b).map h) := by
  have H : IsPullback
      (actualTailBaseChangeTransition p h ≫ pullback.fst _ _)
      (pullback.snd p ((actualTailSpecStructure O b).app i)) p
      ((actualTailSpecDiagram O b).map h ≫ (actualTailSpecStructure O b).app j) := by
    rw [actualTailBaseChangeTransition_fst,actualTailSpecStructure_naturality]
    exact IsPullback.of_hasPullback _ _
  exact H.of_right (actualTailBaseChangeTransition_snd p h)
    (IsPullback.of_hasPullback _ _)

instance actualTailBaseChangeDiagram_affineHom
    {i j : (Under b)ᵒᵖ} (h : i ⟶ j) :
    IsAffineHom ((actualTailBaseChangeDiagram p).map h) :=
  MorphismProperty.of_isPullback (actualTailBaseChangeTransition_isPullback p h).flip
    (inferInstance : IsAffineHom ((actualTailSpecDiagram O b).map h))

end VasiuICM
#print axioms VasiuICM.actualTailBaseChangeTransition_isPullback
#print axioms VasiuICM.actualTailBaseChangeDiagram
