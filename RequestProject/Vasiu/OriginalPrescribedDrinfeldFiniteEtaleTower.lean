import RequestProject.Concrete.FiniteEtaleTower
import RequestProject.Vasiu.OriginalPrescribedDrinfeldRingDiagram
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionFiniteEtale
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionSurjective
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSurjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual original prescribed divisibility system as a concrete finite
étale tower. Its index remains precisely three-divisible invertible integer
levels, with no compact-open or full prime-to-p identification asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def originalPrescribedFiniteEtaleTower :
    ProEtale.FiniteEtaleTower (Spec (CommRingCat.of (CoordinateRing R))) where
  Level := ThreeDivisibleUnitDrinfeldLevel R
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj i := Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
  toBase i := (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap
  toBase_etale i := ((originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap_finiteEtale i.property).2
  toBase_surjective i := originalPrescribedDrinfeld_baseMap_surjective R i.property _
  transition {i j} h := originalPrescribedDrinfeldTransitionMap R
    (show i.val ≤ j.val from h) i.property
    (originalPrescribedDrinfeldAlgebra R i.val i.property)
    (originalPrescribedDrinfeldAlgebra R j.val j.property)
  transition_surjective {i j} h := originalPrescribedDrinfeldTransitionMap_surjective R _ _ _ _
  transition_over {i j} h := originalPrescribedDrinfeldTransitionMap_over R _ _ _ _
  transition_id i := originalPrescribedDrinfeldTransitionMap_refl R _ _ _
  transition_comp {i j k} hij hjk := originalPrescribedDrinfeldTransitionMap_comp R
    (show i.val ≤ j.val from hij) (show j.val ≤ k.val from hjk) i.property j.property _ _ _

theorem originalPrescribedFiniteEtaleTower_transition_finite
    {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) :
    IsFinite ((originalPrescribedFiniteEtaleTower R).transition h) :=
  (originalPrescribedDrinfeldTransitionMap_finiteEtale R
    (show i.val ≤ j.val from h) i.property _ _).1

def originalPrescribedFiniteEtaleTowerDiagramIso :
    (originalPrescribedFiniteEtaleTower R).diagram ≅ originalPrescribedDrinfeldDiagram R :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    change originalPrescribedDrinfeldTransitionMap R
      (show j.unop.val ≤ i.unop.val from leOfHom f.unop) j.unop.property _ _ =
        Spec.map (CommRingCat.ofHom
          (originalPrescribedDrinfeldTransition R
            (show j.unop.val ≤ i.unop.val from leOfHom f.unop) j.unop.property _ _).toRingHom)
    exact (originalPrescribedDrinfeldTransition_spec R _ _ _ _).symm)

@[simp] theorem originalPrescribedFiniteEtaleTowerDiagramIso_hom_app
    (i : (ThreeDivisibleUnitDrinfeldLevel R)ᵒᵖ) :
    (originalPrescribedFiniteEtaleTowerDiagramIso R).hom.app i = 𝟙 _ := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedFiniteEtaleTower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedFiniteEtaleTower_transition_finite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedFiniteEtaleTowerDiagramIso
