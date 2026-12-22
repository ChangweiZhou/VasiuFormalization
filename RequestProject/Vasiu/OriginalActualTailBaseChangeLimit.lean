import RequestProject.Vasiu.OriginalActualTailBaseChangeDiagram
import Mathlib.CategoryTheory.Filtered.Connected

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual base change of any fixed scheme is the LIMIT of its finite
coefficient base changes. Native connected-limit/pullback preservation is
applied to proved Cartesian squares, not assumed as a model property. -/
/- Actual original index tail adaptation. -/
set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
open StandardModularUniversalProjectiveCurve
variable {O : Type} [CommRing O] {b : ThreeDivisibleUnitDrinfeldLevel O}
  {X : Scheme} (p : X ⟶ Spec (.of (actualStageRing O b)))

theorem actualTailSpecCone_structure_app (i : (Under b)ᵒᵖ) :
    (actualTailSpecCone O b).π.app i ≫ (actualTailSpecStructure O b).app i =
      Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b)) :=
  NatTrans.congr_app (actualTailSpecCone_structure O b) i

def actualTailBaseChangeProjection (i : (Under b)ᵒᵖ) :
    pullback p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b))) ⟶
      actualTailBaseChangeObj p i :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ (actualTailSpecCone O b).π.app i) (by
      rw [Category.assoc,actualTailSpecCone_structure_app]
      exact pullback.condition)

@[reassoc (attr := simp)]
theorem actualTailBaseChangeProjection_fst (i : (Under b)ᵒᵖ) :
    actualTailBaseChangeProjection p i ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem actualTailBaseChangeProjection_snd (i : (Under b)ᵒᵖ) :
    actualTailBaseChangeProjection p i ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (actualTailSpecCone O b).π.app i :=
  pullback.lift_snd ..

def actualTailBaseChangeCone : Cone (actualTailBaseChangeDiagram (O := O) (b := b) p) where
  pt := pullback p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b)))
  π :=
    { app := actualTailBaseChangeProjection p
      naturality := fun i j h => by
        dsimp only [Functor.const_obj_map,Category.id_comp]
        change actualTailBaseChangeProjection p j =
          actualTailBaseChangeProjection p i ≫ actualTailBaseChangeTransition p h
        apply pullback.hom_ext
        · simp only [Category.assoc, actualTailBaseChangeTransition_fst,
            actualTailBaseChangeProjection_fst]
        · simp only [Category.assoc, actualTailBaseChangeTransition_snd,
            actualTailBaseChangeProjection_snd_assoc,
            actualTailBaseChangeProjection_snd]
          rw [(actualTailSpecCone O b).w h] }

theorem actualTailBaseChangeProjection_isPullback (i : (Under b)ᵒᵖ) :
    IsPullback (actualTailBaseChangeProjection p i) (pullback.snd _ _)
      (pullback.snd _ _) ((actualTailSpecCone O b).π.app i) := by
  have H : IsPullback
      (actualTailBaseChangeProjection p i ≫ pullback.fst _ _)
      (pullback.snd p (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing O b)))) p
      ((actualTailSpecCone O b).π.app i ≫ (actualTailSpecStructure O b).app i) := by
    rw [actualTailBaseChangeProjection_fst,actualTailSpecCone_structure_app]
    exact IsPullback.of_hasPullback _ _
  exact H.of_right (actualTailBaseChangeProjection_snd p i)
    (IsPullback.of_hasPullback _ _)

def actualTailBaseChangeConeIsLimit : IsLimit (actualTailBaseChangeCone (O := O) (b := b) p) := by
  letI : IsConnected (Under b)ᵒᵖ := IsCofiltered.isConnected _
  let α := actualTailBaseChangeStructure (O := O) (b := b) p
  let cF := actualTailBaseChangeCone (O := O) (b := b) p
  let cG := actualTailSpecCone O b
  let f : (Cones.postcompose α).obj cF ⟶ cG :=
    { hom := pullback.snd _ _
      w := fun i => (actualTailBaseChangeProjection_snd p i).symm }
  exact isLimitOfIsPullbackOfIsConnected α cF cG f
    (fun i => actualTailBaseChangeProjection_isPullback p i)
    (actualTailSpecConeIsLimit O b)

end VasiuICM
#print axioms VasiuICM.actualTailBaseChangeProjection_isPullback
#print axioms VasiuICM.actualTailBaseChangeConeIsLimit
