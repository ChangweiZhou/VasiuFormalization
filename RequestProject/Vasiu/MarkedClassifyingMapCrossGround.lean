import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMap
import RequestProject.Vasiu.StandardModularLevelThreeNormalBaseChange
import RequestProject.Vasiu.StandardModularLevelThreeLocalClassifyingGluing

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularIntegralLevelThree
open VasiuFLT.ModularCurve
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Ground restriction of an actual coefficient algebra map. -/
def coordinateAlgHomRestrictGround (phi : CoordinateRing S →ₐ[S] T) :
    CoordinateRing R →ₐ[R] T where
  toRingHom := phi.toRingHom.comp (coordMap R S)
  commutes' r := by
    change phi (coordMap R S (algebraMap R (CoordinateRing R) r)) = algebraMap R T r
    rw [coordMap_algebraMap,phi.commutes,← IsScalarTower.algebraMap_apply R S T]

/-- Both sides evaluate the SAME normalized parameters B,C. -/
theorem markedClassifyingMap_crossGround
    (W : WeierstrassCurve T) (hu : IsUnit ((3:T)*W.Δ))
    (D : LevelPData T) (hD : IsLevelPStructure W 3 D) :
    coordinateAlgHomRestrictGround R S (markedClassifyingMap S W hu D hD) =
      markedClassifyingMap R W hu D hD := by
  apply coordinateAlgHom_ext R
  · change markedClassifyingMap S W hu D hD (coordMap R S (bCoord R)) = _
    rw [coordMap_bCoord]
    simp only [markedClassifyingMap,normalParameterEval_bCoord]
  · change markedClassifyingMap S W hu D hD (coordMap R S (cCoord R)) = _
    rw [coordMap_cCoord]
    simp only [markedClassifyingMap,normalParameterEval_cCoord]

@[reassoc] theorem markedClassifierMorphism_crossGround (P : MarkedPresentation T) :
    markedClassifierMorphism S P ≫ Spec.map (CommRingCat.ofHom (coordMap R S)) =
      markedClassifierMorphism R P := by
  have hAlg := markedClassifyingMap_crossGround R S
    P.curve P.unit_condition P.marking P.isLevel
  have hRing :
      (markedClassifyingMap S P.curve P.unit_condition P.marking P.isLevel).toRingHom.comp
        (coordMap R S) =
      (markedClassifyingMap R P.curve P.unit_condition P.marking P.isLevel).toRingHom :=
    congrArg AlgHom.toRingHom hAlg
  have hCat :
      CommRingCat.ofHom (coordMap R S) ≫
        CommRingCat.ofHom
          (markedClassifyingMap S P.curve P.unit_condition P.marking P.isLevel).toRingHom =
      CommRingCat.ofHom
        (markedClassifyingMap R P.curve P.unit_condition P.marking P.isLevel).toRingHom := by
    apply CommRingCat.hom_ext
    exact hRing
  dsimp only [markedClassifierMorphism]
  rw [← Spec.map_comp, hCat]

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedClassifyingMap_crossGround
#print axioms VasiuICM.StandardModularIntegralLevelThree.markedClassifierMorphism_crossGround
