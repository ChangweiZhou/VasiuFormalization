import RequestProject.Reuse.ActualStageAtlasRingDiagram
import RequestProject.Vasiu.OriginalActualStageFiniteFamilyModel
import RequestProject.Vasiu.OriginalActualStageFiniteDiagram
import RequestProject.Vasiu.AbelianArbitraryDimensionFiniteAtlas
import Mathlib.CategoryTheory.InducedCategory

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual-stage input producer, not a scheme-descent theorem.
All chart algebras and restrictions are those of the original abelian scheme.
No stage coherence or tensor isomorphism is assumed in the final producer. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

/-- Output retains the actual original stage, not a finitely generated subalgebra. -/
structure ProducedRingDiagram (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R))))
    {ι : Type} (U : ι → A.carrier.affineOpens) where
  stage : ThreeDivisibleUnitDrinfeldLevel R
  above : i ≤ stage
  rings : ι → Type
  ring : ∀ z, CommRing (rings z)
  algebra : ∀ z, letI := ring z; Algebra (actualStageRing R stage) (rings z)
  finitePresentation : ∀ z, letI := ring z; letI := algebra z;
    Algebra.FinitePresentation (actualStageRing R stage) (rings z)
  diagram :
    letI := ring
    letI := algebra
    letI := actualStageFullAlgebra R stage
    RingDiagram A U (actualStageRing R stage) rings

section FromModels
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R))))
variable {ι : Type} [Fintype ι] (U : ι → A.carrier.affineOpens)
local instance atlasProducerFullAlgebra :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance atlasProducerTailAlgebra (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
local instance atlasProducerSectionAlgebra (z : ι) :
    Algebra (originalPrescribedDrinfeldLimitRing R) Γ(A.carrier,(U z).1) :=
  A.hom.sectionsAlgebra (U z).1

/-- The sole intermediate input is the object models supplied by M1184.
M1188 supplies every restriction and its coherence at one later actual stage. -/
theorem ringDiagram_from_actualModels
    (B : ι → Type) [∀ z, CommRing (B z)]
    [∀ z, Algebra (actualStageRing R i) (B z)]
    [∀ z, Algebra.FinitePresentation (actualStageRing R i) (B z)]
    (E : ∀ z, originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B z
      ≃ₐ[originalPrescribedDrinfeldLimitRing R] Γ(A.carrier,(U z).1)) :
    Nonempty (ProducedRingDiagram R i A U) := by
  classical
  let J := InducedCategory A.carrier.Opensᵒᵖ (fun z : ι => Opposite.op (U z).1)
  -- Lean 4.31: `inferInstanceAs` here makes an auxiliary definition that the kernel rejects.
  letI : Fintype J := (inferInstance : Fintype ι)
  letI : ∀ X Y : J, Subsingleton (X ⟶ Y) := fun X Y =>
    ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  letI : ∀ X Y : J, Fintype (X ⟶ Y) := fun X Y => Fintype.ofFinite _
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
    change (E Z).symm ((A.carrier.presheaf.map ((h.hom ≫ k.hom))) (E X x)) =
      (E Z).symm ((A.carrier.presheaf.map k.hom)
        ((E Y) ((E Y).symm ((A.carrier.presheaf.map h.hom) (E X x)))))
    simp only [AlgEquiv.apply_symm_apply,Functor.map_comp]
    rfl
  obtain ⟨j,F0,hF0,hid0,hcomp0⟩ :=
    originalActualStage_finiteDiagram_descends R i J B (@F) hid (@hcomp)
  letI : Algebra (actualStageRing R j.right) (originalPrescribedDrinfeldLimitRing R) :=
    actualStageFullAlgebra R j.right
  letI : IsScalarTower (actualStageRing R i) (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      exact (congrArg (fun f : actualStageRing R i ⟶ originalPrescribedDrinfeldLimitRing R => f x)
        (colimit.w (originalPrescribedDrinfeldRingDiagram R) j.hom)).symm
  let B' (z : ι) := actualStageRing R j.right ⊗[actualStageRing R i] B z
  let tau (z : ι) := actualStageTensorToFull R i (B z) j
  let coeff (z : ι) : B' z →+* Γ(A.carrier,(U z).1) :=
    (E z).toRingHom.comp (tau z).toRingHom
  let cancel (z : ι) := Algebra.TensorProduct.cancelBaseChange
    (actualStageRing R i) (actualStageRing R j.right)
    (originalPrescribedDrinfeldLimitRing R) (originalPrescribedDrinfeldLimitRing R) (B z)
  let cmp (z : ι) : B' z ⊗[actualStageRing R j.right] originalPrescribedDrinfeldLimitRing R
      ≃+* Γ(A.carrier,(U z).1) :=
    ((Algebra.TensorProduct.comm (actualStageRing R j.right) (B' z)
      (originalPrescribedDrinfeldLimitRing R)).toRingEquiv.trans
      (cancel z).toRingEquiv).trans (E z).toRingEquiv
  have hleft (z : ι) (x : B' z) : cmp z (x ⊗ₜ (1 : originalPrescribedDrinfeldLimitRing R)) = coeff z x := by
    induction x using TensorProduct.induction_on with
    | zero => simp [cmp,coeff]
    | tmul r b =>
      change E z (cancel z (1 ⊗ₜ[actualStageRing R j.right] (r ⊗ₜ[actualStageRing R i] b))) =
        E z (actualStageToFullAlgHom R i j r ⊗ₜ[actualStageRing R i] b)
      simp only [cancel, Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, (cmp z).map_add, (coeff z).map_add, hx, hy]
  have hright (z : ι) (r : originalPrescribedDrinfeldLimitRing R) :
      cmp z ((1 : B' z) ⊗ₜ r) = algebraMap _ Γ(A.carrier,(U z).1) r := by
    change E z (cancel z (r ⊗ₜ[actualStageRing R j.right]
      ((1:actualStageRing R j.right) ⊗ₜ[actualStageRing R i] (1:B z)))) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
    exact (E z).commutes r
  let arrow (x y : J) (h : (U y).1 ≤ (U x).1) :
      x ⟶ y := InducedCategory.homMk (homOfLE h).op
  let D : RingDiagram A U (actualStageRing R j.right) B' := {
    stageRestriction := fun a => F0 (arrow a.1.1 a.1.2 a.2)
    identity := fun x => by simpa only [arrow] using! hid0 x
    composition := fun x y z hyx hzy => by
      simpa only [arrow] using! (hcomp0 (arrow x y hyx) (arrow y z hzy)).symm
    stageOriginalCoefficientMap := fun z => CommRingCat.ofHom (coeff z)
    stageOriginalCoefficientMap_naturality := by
      intro a
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      have hx := DFunLike.congr_fun (hF0 (arrow a.1.1 a.1.2 a.2)) x
      change tau a.1.2 (F0 (arrow a.1.1 a.1.2 a.2) x) =
        (E a.1.2).symm (res (arrow a.1.1 a.1.2 a.2)
          (E a.1.1 (tau a.1.1 x))) at hx
      change E a.1.2 (tau a.1.2 (F0 (arrow a.1.1 a.1.2 a.2) x)) =
        res (arrow a.1.1 a.1.2 a.2) (E a.1.1 (tau a.1.1 x))
      rw [hx, (E a.1.2).apply_symm_apply]
    stageOriginalTensorIso := fun z => (cmp z).toCommRingCatIso
    stageOriginalTensorIso_left := by
      intro z
      apply CommRingCat.hom_ext
      exact RingHom.ext (hleft z)
    stageOriginalTensorIso_right := by
      intro z
      apply CommRingCat.hom_ext
      exact RingHom.ext (hright z) }
  exact ⟨{ stage := j.right, above := leOfHom j.hom, rings := B'
           ring := fun _ => inferInstance, algebra := fun _ => inferInstance
           finitePresentation := fun _ => inferInstance, diagram := D }⟩
end FromModels

/-- No object models or restriction-descent hypotheses remain: finite section
algebras are modeled at one actual stage, then all maps at a later one. -/
theorem finite_actualAtlas_ringDiagram
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R))))
    (n : ℕ) (U : Fin n → A.carrier.affineOpens) :
    Nonempty (ProducedRingDiagram R i A U) := by
  classical
  let S (z : Fin n) : Type := Γ(A.carrier,(U z).1)
  letI : ∀ z, Algebra (originalPrescribedDrinfeldLimitRing R) (S z) :=
    fun z => A.hom.sectionsAlgebra (U z).1
  letI : ∀ z, Algebra.FinitePresentation (originalPrescribedDrinfeldLimitRing R) (S z) :=
    fun z => A.affineAtlas_sections_finitePresentation (U z)
  obtain ⟨j,hij,n0,m0,p0,hmodel⟩ :=
    originalLimit_exists_actualStage_finiteFamily_models R i n S
  letI := actualStageFullAlgebra R j
  let B (z : Fin n) := MvPolynomial (Fin (n0 z)) (actualStageRing R j) ⧸
    Ideal.span (Set.range (p0 z))
  letI : ∀ z, Algebra.FinitePresentation (actualStageRing R j) (B z) :=
    fun z => (hmodel z).1
  let E (z : Fin n) := Classical.choice (hmodel z).2
  obtain ⟨D⟩ := ringDiagram_from_actualModels R j A U B E
  exact ⟨{ D with above := hij.trans D.above }⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.finite_actualAtlas_ringDiagram
