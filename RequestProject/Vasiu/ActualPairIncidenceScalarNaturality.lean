import RequestProject.Vasiu.ActualLocalizedFinalStageFlatten
import RequestProject.Vasiu.ActualLocalizedIdentityRefinement
import RequestProject.Vasiu.ActualLocalizedProductLegs

/-! Scalar incidence naturality for the literal normalized/refined pair models.
The only equality supplied is the finite-index incidence triangle. All localized
maps are the already constructed original maps, not arbitrary comparison data. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance pairIncidenceFullAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R a) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R a
local instance pairIncidenceTailAlgebra (a : ThreeDivisibleUnitDrinfeldLevel R) (b : Under a) :
    Algebra (actualStageRing R a) (actualStageRing R b.right) := actualStageTailAlgebra R a b
variable (i : ThreeDivisibleUnitDrinfeldLevel R)

/-- The actual arrow from a pair's first common stage to its terminal original index. -/
def actualPairFinalIncidence (j : Under i) (l : Under j.right) :
    j ⟶ actualLocalizedFinalIndex R i j (actualLocalizedIdentityIndex R i j) l :=
  Under.homMk ((actualLocalizedIdentityIndex R i j).hom ≫ l.hom) (by
    change j.hom ≫ ((actualLocalizedIdentityIndex R i j).hom ≫ l.hom) =
      (j.hom ≫ (actualLocalizedIdentityIndex R i j).hom) ≫ l.hom
    exact (Category.assoc _ _ _).symm)

/-- The exact scalar map underlying normalization followed by the terminal refinement. -/
def actualPairNormalizedRefinementMap (s : actualStageRing R i)
    (j : Under i) (l : Under j.right) :
    actualLocalizedStageRing R i s j →+*
      actualLocalizedRefinedRing R i s j (actualLocalizedIdentityIndex R i j) l :=
  (actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j)
    (actualLocalizedIdentityIndex R i j) l).comp
      (actualLocalizedIdentityEquiv R i s j).toRingHom

@[simp] theorem actualPairNormalizedRefinementMap_numerator
    (s : actualStageRing R i) (j : Under i) (l : Under j.right)
    (x : actualStageRing R j.right) :
    actualPairNormalizedRefinementMap R i s j l
      (algebraMap _ (actualLocalizedStageRing R i s j) x) =
    algebraMap (actualStageRing R l.right) (actualLocalizedRefinedRing R i s j (actualLocalizedIdentityIndex R i j) l)
      (((originalPrescribedDrinfeldRingDiagram R).map l.hom) x) := by
  change actualLocalizedLaterMap R j.right (actualLocalizedRebasedElement R i s j)
    (actualLocalizedIdentityIndex R i j) l
    (actualLocalizedIdentityEquiv R i s j
      (algebraMap _ (actualLocalizedStageRing R i s j) x)) = _
  rw [actualLocalizedIdentityEquiv_numerator, actualLocalizedLaterMap_numerator]

variable (s t : actualStageRing R i)
  (jp : Under i) (kp : Under jp.right) (lp : Under kp.right)
  (j : Under i) (l : Under j.right) (m : Under i)
  (a : actualLocalizedFinalIndex R i jp kp lp ⟶ j)
  (b : actualLocalizedFinalIndex R i j (actualLocalizedIdentityIndex R i j) l ⟶ m)
  (c : actualLocalizedFinalIndex R i jp kp lp ⟶ m)
  (triangle : (a ≫ actualPairFinalIncidence R i j l) ≫ b = c)

include triangle in
/-- Left patch: pair normalization/refinement then common-stage flattening equals
its own common-stage model followed by the common product restriction. -/
theorem actualPairLeft_incidence_naturality :
    (actualLocalizedRefinedToOriginalStage R i (s*t) j
      (actualLocalizedIdentityIndex R i j) l b).comp
      ((actualPairNormalizedRefinementMap R i (s*t) j l).comp
        ((actualLocalizedStageProductLeft R i s t j).comp
          (actualLocalizedRefinedToOriginalStage R i s jp kp lp a))) =
    (actualLocalizedStageProductLeft R i s t m).comp
      (actualLocalizedRefinedToOriginalStage R i s jp kp lp c) := by
  letI := actualLocalizedRefined_flattenAway R i s jp kp lp
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i)
      (actualStageRing R (actualLocalizedFinalIndex R i jp kp lp).right) s))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedRefinedToOriginalStage_numerator,
    actualLocalizedStageProductLeft_numerator, actualPairNormalizedRefinementMap_numerator]
  have hr := congrArg
    (fun f : actualLocalizedFinalIndex R i jp kp lp ⟶ m => f.right) triangle
  change (a.right ≫ (𝟙 _ ≫ l.hom)) ≫ b.right = c.right at hr
  simp only [Category.id_comp] at hr
  have hx := congrArg (fun f => ((originalPrescribedDrinfeldRingDiagram R).map f) x) hr
  simp only [Functor.map_comp, CommRingCat.comp_apply] at hx
  exact congrArg (algebraMap (actualStageRing R m.right)
    (actualLocalizedStageRing R i (s*t) m)) hx

include triangle in
/-- Right patch, with the same actual finite-index incidence equation. -/
theorem actualPairRight_incidence_naturality :
    (actualLocalizedRefinedToOriginalStage R i (s*t) j
      (actualLocalizedIdentityIndex R i j) l b).comp
      ((actualPairNormalizedRefinementMap R i (s*t) j l).comp
        ((actualLocalizedStageProductRight R i s t j).comp
          (actualLocalizedRefinedToOriginalStage R i t jp kp lp a))) =
    (actualLocalizedStageProductRight R i s t m).comp
      (actualLocalizedRefinedToOriginalStage R i t jp kp lp c) := by
  letI := actualLocalizedRefined_flattenAway R i t jp kp lp
  apply IsLocalization.ringHom_ext (Submonoid.powers
    (algebraMap (actualStageRing R i)
      (actualStageRing R (actualLocalizedFinalIndex R i jp kp lp).right) t))
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply, actualLocalizedRefinedToOriginalStage_numerator,
    actualLocalizedStageProductRight_numerator, actualPairNormalizedRefinementMap_numerator]
  have hr := congrArg
    (fun f : actualLocalizedFinalIndex R i jp kp lp ⟶ m => f.right) triangle
  change (a.right ≫ (𝟙 _ ≫ l.hom)) ≫ b.right = c.right at hr
  simp only [Category.id_comp] at hr
  have hx := congrArg (fun f => ((originalPrescribedDrinfeldRingDiagram R).map f) x) hr
  simp only [Functor.map_comp, CommRingCat.comp_apply] at hx
  exact congrArg (algebraMap (actualStageRing R m.right)
    (actualLocalizedStageRing R i (s*t) m)) hx

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualPairLeft_incidence_naturality
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualPairRight_incidence_naturality
