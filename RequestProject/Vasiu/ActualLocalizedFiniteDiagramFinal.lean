import RequestProject.Vasiu.ActualLocalizedFiniteDiagramCore
import RequestProject.Vasiu.ActualLocalizedScalarTowers

/-! Actual one-principal finite diagrams at a refinement of ANY chosen original
model stage. All localization/scalar hypotheses of the core producer are
constructed here from the literal original maps. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
attribute [local instance 2000] Algebra.toSMul
namespace VasiuICM.StandardModularUniversalProjectiveCurve
universe u v
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance finalLocalizedFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R l
local instance finalLocalizedTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) (k : Under l) :
    Algebra (actualStageRing R l) (actualStageRing R k.right) := actualStageTailAlgebra R l k
variable (s : actualStageRing R i) (j : Under i)
variable (J : Type u) [Category.{v} J] [Fintype J] [∀ X Y : J, Fintype (X ⟶ Y)]
variable (A : J → Type) [∀ X, CommRing (A X)]
variable [∀ X, Algebra (actualLocalizedStageRing R i s j) (A X)]
variable [∀ X, Algebra.FinitePresentation (actualLocalizedStageRing R i s j) (A X)]

/-- Concrete actual localized diagram; all scalar data are installed explicitly. -/
theorem actualLocalized_finiteDiagram_descends :
  letI finalLocalizedKBase : Algebra (actualStageRing R j.right)
      (actualLocalizedFullRing R i s) := actualLocalizedFullStageAlgebra R i s j
  letI finalLocalizedKC : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedFullRing R i s) := actualLocalizedFullLocalizedAlgebra R i s j
  letI finalLocalizedKFullTower : IsScalarTower (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullStageTower R i s j
  letI finalLocalizedKCTower : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullLocalizationTower R i s j
  letI finalLocalizedKAway : IsLocalization.Away
      (algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedRebasedElement R i s j)) (actualLocalizedFullRing R i s) :=
    actualLocalizedFull_rebasedAway R i s j
  letI finalLocalizedLaterBase (k : Under j.right) : Algebra (actualStageRing R j.right)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseAlgebra R i s j k
  letI finalLocalizedLaterC (k : Under j.right) : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterAlgebra R i s j k
  letI finalLocalizedLaterBTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualStageRing R k.right)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseTower R i s j k
  letI finalLocalizedLaterCTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualLocalizedStageRing R i s j)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterTower R i s j k

  letI (X : J) : Algebra (actualStageRing R j.right) (A X) :=
    ((algebraMap (actualLocalizedStageRing R i s j) (A X)).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))).toAlgebra
  letI (X : J) : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (A X) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI (k : Under j.right) (X : J) :
      Algebra (actualLocalizedLaterRing R i s j k)
        (actualStageRing R k.right ⊗[actualStageRing R j.right] A X) :=
    LocalizedTensor.rawLocalizedAlgebra (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) (A X) (actualLocalizedRebasedElement R i s j)
  ∀ (F : ∀ {X Y : J}, (X ⟶ Y) →
      actualLocalizedFullRing R i s ⊗[actualLocalizedStageRing R i s j] A X →ₐ[
        actualLocalizedFullRing R i s]
      actualLocalizedFullRing R i s ⊗[actualLocalizedStageRing R i s j] A Y)
    (hId : ∀ X, F (𝟙 X) = AlgHom.id _ _)
    (hComp : ∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
      F (f ≫ g) = (F g).comp (F f)),
    ∃ k : Under j.right, ∃ F0 : ∀ {X Y : J}, (X ⟶ Y) →
      actualStageRing R k.right ⊗[actualStageRing R j.right] A X →ₐ[
        actualLocalizedLaterRing R i s j k]
      actualStageRing R k.right ⊗[actualStageRing R j.right] A Y,
      (∀ X, Algebra.FinitePresentation (actualLocalizedLaterRing R i s j k)
        (actualStageRing R k.right ⊗[actualStageRing R j.right] A X)) ∧
      (∀ {X Y : J} (f : X ⟶ Y)
          (x : actualStageRing R k.right ⊗[actualStageRing R j.right] A X),
        LocalizedTensor.comparison (actualStageRing R j.right)
          (actualLocalizedStageRing R i s j) (originalPrescribedDrinfeldLimitRing R)
          (actualLocalizedFullRing R i s) (A Y) (actualLocalizedRebasedElement R i s j)
          (actualStageTensorToFull R j.right (A Y) k (F0 f x)) =
        F f (LocalizedTensor.comparison (actualStageRing R j.right)
          (actualLocalizedStageRing R i s j) (originalPrescribedDrinfeldLimitRing R)
          (actualLocalizedFullRing R i s) (A X) (actualLocalizedRebasedElement R i s j)
          (actualStageTensorToFull R j.right (A X) k x))) ∧
      (∀ X, F0 (𝟙 X) = AlgHom.id _ _) ∧
      (∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
        F0 (f ≫ g) = (F0 g).comp (F0 f)) := by
  letI finalLocalizedKBase : Algebra (actualStageRing R j.right)
      (actualLocalizedFullRing R i s) := actualLocalizedFullStageAlgebra R i s j
  letI finalLocalizedKC : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedFullRing R i s) := actualLocalizedFullLocalizedAlgebra R i s j
  letI finalLocalizedKFullTower : IsScalarTower (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullStageTower R i s j
  letI finalLocalizedKCTower : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullLocalizationTower R i s j
  letI finalLocalizedKAway : IsLocalization.Away
      (algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedRebasedElement R i s j)) (actualLocalizedFullRing R i s) :=
    actualLocalizedFull_rebasedAway R i s j
  letI finalLocalizedLaterBase (k : Under j.right) : Algebra (actualStageRing R j.right)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseAlgebra R i s j k
  letI finalLocalizedLaterC (k : Under j.right) : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterAlgebra R i s j k
  letI finalLocalizedLaterBTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualStageRing R k.right)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseTower R i s j k
  letI finalLocalizedLaterCTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualLocalizedStageRing R i s j)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterTower R i s j k

  letI (X : J) : Algebra (actualStageRing R j.right) (A X) :=
    ((algebraMap (actualLocalizedStageRing R i s j) (A X)).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))).toAlgebra
  letI (X : J) : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (A X) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI (k : Under j.right) (X : J) :
      Algebra (actualLocalizedLaterRing R i s j k)
        (actualStageRing R k.right ⊗[actualStageRing R j.right] A X) :=
    LocalizedTensor.rawLocalizedAlgebra (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) (A X) (actualLocalizedRebasedElement R i s j)
  intro F hId hComp
  exact actualStage_localized_finiteDiagram_descends R j.right
    (actualLocalizedRebasedElement R i s j) (actualLocalizedStageRing R i s j)
    (actualLocalizedFullRing R i s) (actualLocalizedLaterRing R i s j) J A F hId hComp

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalized_finiteDiagram_descends
