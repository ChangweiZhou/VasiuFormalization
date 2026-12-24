import RequestProject.Vasiu.OriginalActualStageFiniteDiagram
import RequestProject.Reuse.LocalizedTensorComparisonLinear
import RequestProject.Reuse.LocalizedTensorScalarAction

/-! Actual-stage diagram producer. The auxiliary C,K,Ck parameters
are localization presentations, not maps to the unlocalized full ring. The
concrete actual-i/s/j wrapper installs the canonical localization instances. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
universe u v
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance localizedCoreFullAlgebra :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance localizedCoreTailAlgebra (k : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R k.right) := actualStageTailAlgebra R i k
variable (s : actualStageRing R i)
variable (C K : Type) [CommRing C] [CommRing K]
variable [Algebra (actualStageRing R i) C] [IsLocalization.Away s C]
variable [Algebra (originalPrescribedDrinfeldLimitRing R) K]
variable [Algebra (actualStageRing R i) K] [Algebra C K]
variable [IsScalarTower (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) K]
variable [IsScalarTower (actualStageRing R i) C K]
variable [IsLocalization.Away
  (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s) K]
variable (Ck : Under i → Type) [∀ k, CommRing (Ck k)]
variable [∀ k, Algebra (actualStageRing R k.right) (Ck k)]
variable [∀ k, Algebra (actualStageRing R i) (Ck k)] [∀ k, Algebra C (Ck k)]
variable [∀ k, IsScalarTower (actualStageRing R i) (actualStageRing R k.right) (Ck k)]
variable [∀ k, IsScalarTower (actualStageRing R i) C (Ck k)]
variable [∀ k, IsLocalization.Away
  (algebraMap (actualStageRing R i) (actualStageRing R k.right) s) (Ck k)]
variable (J : Type u) [Category.{v} J] [Fintype J] [∀ X Y : J, Fintype (X ⟶ Y)]
variable (A : J → Type) [∀ X, CommRing (A X)]
variable [∀ X, Algebra C (A X)] [∀ X, Algebra (actualStageRing R i) (A X)]
variable [∀ X, IsScalarTower (actualStageRing R i) C (A X)]
variable [∀ X, Algebra.FinitePresentation C (A X)]

/-- Exact localized diagram at one actual refinement. The comparison equation
is pointwise on the literal tensor cocone, so neither tensor naturality nor
an implicit localization-to-full scalar map is assumed. -/
theorem actualStage_localized_finiteDiagram_descends
    (F : ∀ {X Y : J}, (X ⟶ Y) → K ⊗[C] A X →ₐ[K] K ⊗[C] A Y)
    (hId : ∀ X, F (𝟙 X) = AlgHom.id _ _)
    (hComp : ∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
      F (f ≫ g) = (F g).comp (F f)) :
    letI (k : Under i) (X : J) :
      Algebra (Ck k) (actualStageRing R k.right ⊗[actualStageRing R i] A X) :=
      LocalizedTensor.rawLocalizedAlgebra (actualStageRing R i) C
        (actualStageRing R k.right) (Ck k) (A X) s
    ∃ k : Under i, ∃ F0 : ∀ {X Y : J}, (X ⟶ Y) →
      actualStageRing R k.right ⊗[actualStageRing R i] A X →ₐ[Ck k]
      actualStageRing R k.right ⊗[actualStageRing R i] A Y,
      (∀ X, Algebra.FinitePresentation (Ck k)
        (actualStageRing R k.right ⊗[actualStageRing R i] A X)) ∧
      (∀ {X Y : J} (f : X ⟶ Y)
          (x : actualStageRing R k.right ⊗[actualStageRing R i] A X),
        LocalizedTensor.comparison (actualStageRing R i) C
          (originalPrescribedDrinfeldLimitRing R) K (A Y) s
          (actualStageTensorToFull R i (A Y) k (F0 f x)) =
        F f (LocalizedTensor.comparison (actualStageRing R i) C
          (originalPrescribedDrinfeldLimitRing R) K (A X) s
          (actualStageTensorToFull R i (A X) k x))) ∧
      (∀ X, F0 (𝟙 X) = AlgHom.id _ _) ∧
      (∀ {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z),
        F0 (f ≫ g) = (F0 g).comp (F0 f)) := by
  classical
  letI (k : Under i) (X : J) :
      Algebra (Ck k) (actualStageRing R k.right ⊗[actualStageRing R i] A X) :=
    LocalizedTensor.rawLocalizedAlgebra (actualStageRing R i) C
      (actualStageRing R k.right) (Ck k) (A X) s
  letI (k : Under i) (X : J) :
      IsScalarTower (actualStageRing R k.right) (Ck k)
        (actualStageRing R k.right ⊗[actualStageRing R i] A X) :=
    LocalizedTensor.rawLocalizedScalarTower (actualStageRing R i) C
      (actualStageRing R k.right) (Ck k) (A X) s
  letI (X : J) : Algebra.FinitePresentation (actualStageRing R i) (A X) :=
    finitePresentation_of_localizedScalars (actualStageRing R i) C (A X) s
  letI (X : J) : Algebra (originalPrescribedDrinfeldLimitRing R) (K ⊗[C] A X) :=
    LocalizedTensor.targetLAlgebra C (originalPrescribedDrinfeldLimitRing R) K (A X)
  -- Dec 2 Mathlib: `≃ₐ`/`→ₐ` now synthesize their `SMul` separately; this keeps it the action of
  -- the local `Algebra` above instead of `TensorProduct.leftHasSMul`.
  letI (X : J) : SMul (originalPrescribedDrinfeldLimitRing R) (K ⊗[C] A X) :=
    (LocalizedTensor.targetLAlgebra C (originalPrescribedDrinfeldLimitRing R) K (A X)).toSMul
  let e (X : J) :=
    LocalizedTensor.comparisonAlgEquiv (actualStageRing R i) C
      (originalPrescribedDrinfeldLimitRing R) K (A X) s
  let FL {X Y : J} (f : X ⟶ Y) : K ⊗[C] A X →ₐ[
      originalPrescribedDrinfeldLimitRing R] K ⊗[C] A Y :=
    { toRingHom := (F f).toRingHom
      commutes' := by
        intro l
        exact (F f).commutes (algebraMap (originalPrescribedDrinfeldLimitRing R) K l) }
  let G {X Y : J} (f : X ⟶ Y) :=
    (e Y).symm.toAlgHom.comp ((FL f).comp (e X).toAlgHom)
  have hGid (X : J) : G (𝟙 X) = AlgHom.id _ _ := by
    apply AlgHom.ext
    intro x
    change (e X).symm (F (𝟙 X) (e X x)) = x
    rw [hId]
    exact (e X).symm_apply_apply x
  have hGcomp {X Y Z : J} (f : X ⟶ Y) (g : Y ⟶ Z) :
      G (f ≫ g) = (G g).comp (G f) := by
    apply AlgHom.ext
    intro x
    change (e Z).symm (F (f ≫ g) (e X x)) =
      (e Z).symm (F g (e Y ((e Y).symm (F f (e X x)))))
    rw [AlgEquiv.apply_symm_apply,hComp]
    rfl
  obtain ⟨k,G0,hG0,h0id,h0comp⟩ :=
    originalActualStage_finiteDiagram_descends R i J A G hGid (fun f g => hGcomp f g)
  let F0 {X Y : J} (f : X ⟶ Y) :
      actualStageRing R k.right ⊗[actualStageRing R i] A X →ₐ[Ck k]
      actualStageRing R k.right ⊗[actualStageRing R i] A Y :=
    localizedScalarUpgrade (C := Ck k)
      (algebraMap (actualStageRing R i) (actualStageRing R k.right) s) (G0 f)
  refine ⟨k,@F0,?_,?_,?_,?_⟩
  · intro X
    exact LocalizedTensor.rawLocalized_finitePresentation (actualStageRing R i) C
      (actualStageRing R k.right) (Ck k) (A X) s
  · intro X Y f x
    have h := DFunLike.congr_fun (hG0 f) x
    have h' := congrArg (e Y) h
    change (e Y) (actualStageTensorToFull R i (A Y) k (G0 f x)) =
      (e Y) ((e Y).symm (F f (e X (actualStageTensorToFull R i (A X) k x)))) at h'
    simpa only [AlgEquiv.apply_symm_apply] using! h'
  · intro X
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (h0id X) x
  · intro X Y Z f g
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (h0comp f g) x

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStage_localized_finiteDiagram_descends
