import RequestProject.Vasiu.ActualLocalizedAtlas
import RequestProject.Vasiu.ActualLocalizedFiniteDiagramFinal
import RequestProject.Vasiu.ActualLocalizedRefinementReadbacks
import RequestProject.Reuse.LocalizedAtlasTensorComparison
import RequestProject.Reuse.AtlasRingDiagramPointwise
import RequestProject.Vasiu.ActualLocalizedLaterFullScalars
import Mathlib.CategoryTheory.InducedCategory

/-! Assembly on the same original principal patch. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

structure ProducedRebasedLocalizedRingDiagram (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    {ι : Type} (U : ι → A.carrier.affineOpens) where
  modelStage : Under i
  refinement : Under modelStage.right
  compositeImage :
    ((originalPrescribedDrinfeldRingDiagram R).map refinement.hom)
      (((originalPrescribedDrinfeldRingDiagram R).map modelStage.hom) s) =
    ((originalPrescribedDrinfeldRingDiagram R).map
      (actualLocalizedCompositeIndex R i modelStage refinement).hom) s
  rings : ι → Type
  ring : ∀ z, CommRing (rings z)
  algebra : ∀ z, letI := ring z;
    Algebra (actualLocalizedLaterRing R i s modelStage refinement) (rings z)
  finitePresentation : ∀ z, letI := ring z; letI := algebra z;
    Algebra.FinitePresentation (actualLocalizedLaterRing R i s modelStage refinement) (rings z)
  diagram :
    letI := ring
    letI := algebra
    letI rebasedAtlasStructureFull := actualLocalizedLaterFullAlgebra R i s modelStage refinement
    RingDiagram A U (actualLocalizedLaterRing R i s modelStage refinement) rings

 theorem localizedAtlas_ringDiagram_from_explicitModels
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i) (j : Under i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    {ι : Type} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (B : ι → Type) [∀ z, CommRing (B z)]
    [∀ z, Algebra (actualLocalizedStageRing R i s j) (B z)]
    [∀ z, Algebra.FinitePresentation (actualLocalizedStageRing R i s j) (B z)] :
    letI localizedExplicitGround := actualLocalizedFullLocalizedAlgebra R i s j
    ∀ (E : ∀ z, letI := A.hom.sectionsAlgebra (U z).1
      actualLocalizedFullRing R i s ⊗[actualLocalizedStageRing R i s j] B z
        ≃ₐ[actualLocalizedFullRing R i s] Γ(A.carrier,(U z).1)),
    Nonempty (ProducedRebasedLocalizedRingDiagram R i s A U) := by
  classical
  letI localizedExplicitGround := actualLocalizedFullLocalizedAlgebra R i s j
  intro E
  letI rebasedAtlasFullAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) :
      Algebra (actualStageRing R l) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R l
  letI rebasedAtlasTailAlgebra (l : ThreeDivisibleUnitDrinfeldLevel R) (k : Under l) :
      Algebra (actualStageRing R l) (actualStageRing R k.right) := actualStageTailAlgebra R l k
  letI rebasedAtlasSectionsAlgebra (z : ι) :
      Algebra (actualLocalizedFullRing R i s) Γ(A.carrier,(U z).1) :=
    A.hom.sectionsAlgebra (U z).1
  let J := InducedCategory A.carrier.Opensᵒᵖ (fun z : ι => Opposite.op (U z).1)
  -- Lean 4.31: `inferInstanceAs` here makes an auxiliary definition that the kernel rejects.
  letI rebasedAtlasIndexFintype : Fintype J := (inferInstance : Fintype ι)
  letI rebasedAtlasHomSubsingleton : ∀ X Y : J, Subsingleton (X ⟶ Y) := fun X Y =>
    ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  letI rebasedAtlasHomFintype : ∀ X Y : J, Fintype (X ⟶ Y) := fun X Y => Fintype.ofFinite _
  letI rebasedAtlasKBase : Algebra (actualStageRing R j.right)
      (actualLocalizedFullRing R i s) := actualLocalizedFullStageAlgebra R i s j
  letI rebasedAtlasKC : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedFullRing R i s) := actualLocalizedFullLocalizedAlgebra R i s j
  letI rebasedAtlasKFullTower : IsScalarTower (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullStageTower R i s j
  letI rebasedAtlasKCTower : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualLocalizedFullRing R i s) :=
    actualLocalizedFullLocalizationTower R i s j
  letI rebasedAtlasKAway : IsLocalization.Away
      (algebraMap (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R)
        (actualLocalizedRebasedElement R i s j)) (actualLocalizedFullRing R i s) :=
    actualLocalizedFull_rebasedAway R i s j
  letI rebasedAtlasLaterBase (k : Under j.right) : Algebra (actualStageRing R j.right)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseAlgebra R i s j k
  letI rebasedAtlasLaterC (k : Under j.right) : Algebra (actualLocalizedStageRing R i s j)
      (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterAlgebra R i s j k
  letI rebasedAtlasLaterBTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualStageRing R k.right)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterBaseTower R i s j k
  letI rebasedAtlasLaterCTower (k : Under j.right) :
      IsScalarTower (actualStageRing R j.right) (actualLocalizedStageRing R i s j)
        (actualLocalizedLaterRing R i s j k) := actualLocalizedLaterTower R i s j k

  letI rebasedAtlasModelBase (X : J) : Algebra (actualStageRing R j.right) (B X) :=
    ((algebraMap (actualLocalizedStageRing R i s j) (B X)).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j))).toAlgebra
  letI rebasedAtlasModelTower (X : J) : IsScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (B X) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI rebasedAtlasRawAlgebra (k : Under j.right) (X : J) :
      Algebra (actualLocalizedLaterRing R i s j k)
        (actualStageRing R k.right ⊗[actualStageRing R j.right] B X) :=
    LocalizedTensor.rawLocalizedAlgebra (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) (B X) (actualLocalizedRebasedElement R i s j)
  let res {X Y : J} (h : X ⟶ Y) :=
    A.affineAtlasRestriction (U X).1 (U Y).1 (leOfHom h.hom.unop)
  let F {X Y : J} (h : X ⟶ Y) :=
    (E Y).symm.toAlgHom.comp ((res h).comp (E X).toAlgHom)
  have hid (X : J) : F (𝟙 X) = AlgHom.id _ _ := by
    apply AlgHom.ext
    intro x
    change (E X).symm ((A.carrier.presheaf.map (𝟙 _)) (E X x)) = x
    simp
  have hcomp {X Y Z : J} (h : X ⟶ Y) (k : Y ⟶ Z) :
      F (h ≫ k) = (F k).comp (F h) := by
    apply AlgHom.ext
    intro x
    change (E Z).symm ((A.carrier.presheaf.map (h.hom ≫ k.hom)) (E X x)) =
      (E Z).symm ((A.carrier.presheaf.map k.hom)
        ((E Y) ((E Y).symm ((A.carrier.presheaf.map h.hom) (E X x)))))
    simp only [AlgEquiv.apply_symm_apply,Functor.map_comp]
    rfl
  obtain ⟨k,F0,hfp,hF0,hid0,hcomp0⟩ :=
    actualLocalized_finiteDiagram_descends R i s j J B (@F) hid (@hcomp)
  letI rebasedAtlasRjRkFull : IsScalarTower (actualStageRing R j.right)
      (actualStageRing R k.right) (originalPrescribedDrinfeldLimitRing R) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      exact (congrArg (fun f : actualStageRing R j.right ⟶ originalPrescribedDrinfeldLimitRing R => f x)
        (colimit.w (originalPrescribedDrinfeldRingDiagram R) k.hom)).symm
  letI rebasedAtlasRkK := actualLocalizedLaterFullBaseAlgebra R i s j k
  letI rebasedAtlasCkK := actualLocalizedLaterFullAlgebra R i s j k
  letI rebasedAtlasRkLK := actualLocalizedLaterFullBaseTower R i s j k
  letI rebasedAtlasRkCkK := actualLocalizedLaterFullLocalizationTower R i s j k
  letI rebasedAtlasRjRkK := actualLocalizedLaterFullTailTower R i s j k
  letI rebasedAtlasRawTower (z : J) : IsScalarTower (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k)
      (actualStageRing R k.right ⊗[actualStageRing R j.right] B z) :=
    LocalizedTensor.rawLocalizedScalarTower (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) (B z) (actualLocalizedRebasedElement R i s j)
  let B' (z : ι) := actualStageRing R k.right ⊗[actualStageRing R j.right] B z
  let tau (z : ι) :=
    (LocalizedTensor.comparison (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (originalPrescribedDrinfeldLimitRing R)
      (actualLocalizedFullRing R i s) (B z) (actualLocalizedRebasedElement R i s j)).toRingHom.comp
      (actualStageTensorToFull R j.right (B z) k).toRingHom
  let coeff (z : ι) : B' z →+* Γ(A.carrier,(U z).1) :=
    (E z).toRingHom.comp (tau z)
  let cmp (z : ι) : B' z ⊗[actualLocalizedLaterRing R i s j k] actualLocalizedFullRing R i s
      ≃+* Γ(A.carrier,(U z).1) :=
    (LocalizedTensor.atlasComparison (actualStageRing R j.right)
      (actualLocalizedStageRing R i s j) (actualStageRing R k.right)
      (actualLocalizedLaterRing R i s j k) (originalPrescribedDrinfeldLimitRing R)
      (actualLocalizedFullRing R i s) (B z) (actualLocalizedRebasedElement R i s j)).trans
      (E z).toRingEquiv
  have hleft (z : ι) (x : B' z) :
      cmp z (x ⊗ₜ (1 : actualLocalizedFullRing R i s)) = coeff z x := by
    dsimp only [cmp, RingEquiv.trans_apply, coeff, RingHom.comp_apply, tau]
    rw [LocalizedTensor.atlasComparison_left]
    rfl
  have hright (z : ι) (r : actualLocalizedFullRing R i s) :
      cmp z ((1 : B' z) ⊗ₜ r) = algebraMap _ Γ(A.carrier,(U z).1) r := by
    dsimp only [cmp, RingEquiv.trans_apply]
    rw [LocalizedTensor.atlasComparison_right]
    exact (E z).commutes r
  let arrow (x y : J) (h : (U y).1 ≤ (U x).1) :
      x ⟶ y := InducedCategory.homMk (homOfLE h).op
  have hnat (a : {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1}) (x : B' a.1.1) :
      coeff a.1.2 (F0 (arrow a.1.1 a.1.2 a.2) x) =
        (A.carrier.presheaf.map (homOfLE a.2).op) (coeff a.1.1 x) := by
    have hx := hF0 (arrow a.1.1 a.1.2 a.2) x
    change tau a.1.2 (F0 (arrow a.1.1 a.1.2 a.2) x) =
      (E a.1.2).symm (res (arrow a.1.1 a.1.2 a.2)
        (E a.1.1 (tau a.1.1 x))) at hx
    change E a.1.2 (tau a.1.2 (F0 (arrow a.1.1 a.1.2 a.2) x)) =
      res (arrow a.1.1 a.1.2 a.2) (E a.1.1 (tau a.1.1 x))
    exact (congrArg (E a.1.2) hx).trans ((E a.1.2).apply_symm_apply _)
  let D := ringDiagramOfPointwiseData A U (actualLocalizedLaterRing R i s j k) B'
    (fun a => F0 (arrow a.1.1 a.1.2 a.2))
    (fun x => by simpa only [arrow] using! hid0 x)
    (fun x y z hyx hzy => by
      simpa only [arrow] using! (hcomp0 (arrow x y hyx) (arrow y z hzy)).symm)
    coeff hnat cmp hleft hright
  exact ⟨{ modelStage := j, refinement := k
           compositeImage := actualLocalizedCompositeIndex_image R i j k s
           rings := B', ring := fun _ => inferInstance, algebra := fun _ => inferInstance
           finitePresentation := hfp, diagram := D }⟩

/-- Thin adapter: unfold the produced object record only once. -/
 theorem localizedAtlas_ringDiagram_from_models
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    {ι : Type} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (M : ProducedLocalizedObjectModels R i s A U) :
    Nonempty (ProducedRebasedLocalizedRingDiagram R i s A U) := by
  letI localizedExplicitModelRings := M.ring
  letI localizedExplicitModelAlgebras := M.algebra
  letI localizedExplicitModelFP := M.finitePresentation
  exact localizedAtlas_ringDiagram_from_explicitModels R i s M.stage A U M.rings
    M.tensorComparison

 theorem finite_actualLocalizedAtlas_ringDiagram
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    (n : ℕ) (U : Fin n → A.carrier.affineOpens) :
    Nonempty (ProducedRebasedLocalizedRingDiagram R i s A U) := by
  obtain ⟨M⟩ := finite_actualLocalizedAtlas_objectModels R i s A n U
  exact localizedAtlas_ringDiagram_from_models R i s A U M

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.localizedAtlas_ringDiagram_from_models
#print axioms VasiuICM.ActualStageAtlas.finite_actualLocalizedAtlas_ringDiagram

#print axioms VasiuICM.ActualStageAtlas.localizedAtlas_ringDiagram_from_explicitModels
