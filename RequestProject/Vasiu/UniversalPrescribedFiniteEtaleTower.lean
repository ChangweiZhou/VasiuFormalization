import RequestProject.Concrete.FiniteEtaleTower
import RequestProject.Vasiu.UniversalPrescribedTransitionEtale
import RequestProject.Vasiu.UniversalPrescribedThreePowerSurjective

/-! The constructed prescribed-three-power stages as the existing concrete
finite étale tower. This retains the literal stages, coefficient maps and
iterated transition maps. It asserts neither a full prime-to-p identification
nor healthy extension, nor flatness of its inverse limit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedFiniteEtaleTower :
    ProEtale.FiniteEtaleTower (Spec (CommRingCat.of (CoordinateRing R))) where
  Level := ℕ
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  levelDirected := inferInstance
  obj r := Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier)
  toBase r := (prescribedThreePowerAlgebra R r).baseMap
  toBase_etale r := (prescribedThreePowerAlgebra R r).baseMap_finiteEtale.2
  toBase_surjective r := prescribedThreePower_baseMap_surjective R r
  transition h := prescribedThreePowerTransitionLE R h
  transition_surjective h := (prescribedThreePowerTransitionLE_finite_surjective R h).2
  transition_over h := prescribedThreePowerTransitionLE_over R h
  transition_id r := prescribedThreePowerTransitionLE_refl R r
  transition_comp hij hjk := (prescribedThreePowerTransitionLE_comp R hij hjk).symm

theorem prescribedFiniteEtaleTower_transition_finite {i j : ℕ} (h : i ≤ j) :
    IsFinite ((prescribedFiniteEtaleTower R).transition h) :=
  (prescribedThreePowerTransitionLE_finite_surjective R h).1

/-- The tower packaging does not change the native scheme diagram. -/
def prescribedFiniteEtaleTowerDiagramIso :
    (prescribedFiniteEtaleTower R).diagram ≅ prescribedThreePowerDiagram R :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    change (prescribedThreePowerDiagram R).map (homOfLE (leOfHom f.unop)).op =
      (prescribedThreePowerDiagram R).map f
    congr 1)

@[simp] theorem prescribedFiniteEtaleTowerDiagramIso_hom_app (r : ℕᵒᵖ) :
    (prescribedFiniteEtaleTowerDiagramIso R).hom.app r = 𝟙 _ := rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedFiniteEtaleTower
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedFiniteEtaleTower_transition_finite
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedFiniteEtaleTowerDiagramIso
