import RequestProject.Vasiu.OriginalActualStageFiniteScalarMaps
import RequestProject.Vasiu.OriginalActualStageTensorInjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A finite diagram of actual scalar-extended algebras
descends with identity and composition laws produced by faithful reflection.
No coherence of the chosen stage maps is supplied as a premise. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
universe u v
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance finiteDiagramFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance finiteDiagramTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

/-- Full diagram laws yield genuine laws at ONE actual original stage. -/
theorem originalActualStage_finiteDiagram_descends
    (J : Type u) [Category.{v} J] [Fintype J] [∀ X Y : J, Fintype (X ⟶ Y)]
    (A : J → Type) [∀ X, CommRing (A X)]
    [∀ X, Algebra (actualStageRing R i) (A X)]
    [∀ X, Algebra.FinitePresentation (actualStageRing R i) (A X)]
    (F : ∀ {X Y : J}, (X ⟶ Y) →
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A X →ₐ[
        originalPrescribedDrinfeldLimitRing R]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A Y)
    (hId : ∀ X, F (𝟙 X) = AlgHom.id _ _)
    (hComp : ∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
      F (f ≫ g) = (F g).comp (F f)) :
    ∃ j : Under i, ∃ F0 : ∀ {X Y : J}, (X ⟶ Y) →
      actualStageRing R j.right ⊗[actualStageRing R i] A X →ₐ[actualStageRing R j.right]
        actualStageRing R j.right ⊗[actualStageRing R i] A Y,
      (∀ {X Y : J} (f : X ⟶ Y),
        (actualStageTensorToFull R i (A Y) j).comp
            ((F0 f).restrictScalars (actualStageRing R i)) =
          ((F f).restrictScalars (actualStageRing R i)).comp
            (actualStageTensorToFull R i (A X) j)) ∧
      (∀ X, F0 (𝟙 X) = AlgHom.id _ _) ∧
      (∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
        F0 (f ≫ g) = (F0 g).comp (F0 f)) := by
  classical
  let E := Σ X : J, Σ Y : J, X ⟶ Y
  choose j0 g hg using fun z : E =>
    originalActualStage_scalarMap_descends R i (A z.1) (A z.2.1) (F z.2.2)
  obtain ⟨j,hj⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j0)
  let h (z : E) : j0 z ⟶ j :=
    Classical.choice (hj (Finset.mem_image.mpr ⟨z,Finset.mem_univ z,rfl⟩))
  let F0 {X Y : J} (f : X ⟶ Y) :
      actualStageRing R j.right ⊗[actualStageRing R i] A X →ₐ[actualStageRing R j.right]
        actualStageRing R j.right ⊗[actualStageRing R i] A Y :=
    actualStageScalarMapTransport R i (A Y) (A X) (h ⟨X,Y,f⟩) (g ⟨X,Y,f⟩)
  have hF0 {X Y : J} (f : X ⟶ Y) :
      (actualStageTensorToFull R i (A Y) j).comp
          ((F0 f).restrictScalars (actualStageRing R i)) =
        ((F f).restrictScalars (actualStageRing R i)).comp
          (actualStageTensorToFull R i (A X) j) :=
    actualStageScalarMapTransport_full R i (A Y) (A X)
      (h ⟨X,Y,f⟩) (g ⟨X,Y,f⟩) (F f) (hg ⟨X,Y,f⟩)
  have hpoint {X Y : J} (f : X ⟶ Y)
      (x : actualStageRing R j.right ⊗[actualStageRing R i] A X) :
      actualStageTensorToFull R i (A Y) j (F0 f x) =
        F f (actualStageTensorToFull R i (A X) j x) :=
    DFunLike.congr_fun (hF0 f) x
  refine ⟨j,@F0,fun {X Y} f => hF0 f,?_,?_⟩
  · intro X
    apply AlgHom.ext
    intro x
    apply actualStageTensorToFull_injective R i (A X) j
    change actualStageTensorToFull R i (A X) j (F0 (𝟙 X) x) =
      actualStageTensorToFull R i (A X) j x
    rw [hpoint,hId]
    rfl
  · intro X Y Z f g'
    apply AlgHom.ext
    intro x
    apply actualStageTensorToFull_injective R i (A Z) j
    change actualStageTensorToFull R i (A Z) j (F0 (f ≫ g') x) =
      actualStageTensorToFull R i (A Z) j (F0 g' (F0 f x))
    rw [hpoint,hpoint,hpoint,hComp]
    rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalActualStage_finiteDiagram_descends
