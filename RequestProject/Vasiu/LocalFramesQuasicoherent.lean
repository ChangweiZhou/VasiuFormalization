import RequestProject.Vasiu.ModuleLocalHomFrame
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Genuine quasicoherence and finite presentation from original local frames.
Narrow source adaptation of arithmetic-cohomology commit
03b36f2e8cb87677f89b0db236195dbfa1380832:
ClosedImmersion/LineBundleCoherence.lean blob e20ee6ad1dab94db01dc3eea42d857d39f105ca0
(over-site frame iso and local presentations), FinitePresentation.lean blob
620bf01aa62e5c96a2ad9bfca5505e612cfb9617 (free/unit presentation), and
OpenRestriction.lean blob 9ab537377c17cf834a372bfba5842d01c92e64bc (cover criterion).
No affine denominator or cohomology theorem is assumed or imported. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace VasiuICM.LocalFrames

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

section Presentations
variable {C : Type u} [Category.{u} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, (J.over X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
local instance : HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance (X : C) : HasWeakSheafify (J.over X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

private instance presentation_of_iso_finite {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) [IsIso f] (P : SheafOfModules.Presentation M) [P.IsFinite] :
    (P.of_isIso f).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite P.generators.I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite P.relations.I)⟩

private def presentationFree (I : Type u) :
    SheafOfModules.Presentation (SheafOfModules.free (R := R) I) :=
  SheafOfModules.presentationOfIsCokernelFree
    (0 : SheafOfModules.free (R := R) PEmpty.{u+1} ⟶ SheafOfModules.free I)
    (𝟙 (SheafOfModules.free I)) (by simp) (CokernelCofork.IsColimit.ofId _ rfl)

private instance (I : Type u) [Finite I] : (presentationFree (R := R) I).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite PEmpty.{u+1})⟩

private def presentationUnit : SheafOfModules.Presentation (SheafOfModules.unit R) :=
  (presentationFree (R := R) PUnit.{u+1}).of_isIso
    (coproductUniqueIso (fun _ : PUnit.{u+1} => SheafOfModules.unit R)).hom

private instance : (presentationUnit (R := R)).IsFinite := by
  dsimp [presentationUnit]
  infer_instance
end Presentations

/-- Actual compatible coordinates give an iso on the over-open site. -/
def frameOverIsoUnit {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (ξ : Γ(M,U)) (hξ : Scheme.Modules.IsFrameOn ξ U) :
    M.over U ≅ SheafOfModules.unit.{u} (X.ringCatSheaf.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun V => (Scheme.Modules.frameSectionsEquiv ξ hξ V.unop).symm.toModuleIso)
      (fun {V W} f => by
        ext s
        exact Scheme.Modules.frameCoordinates_naturality ξ hξ f.unop s))

private theorem coversTop_of_pointwise {X : Scheme.{u}} (U : X → X.Opens)
    (hx : ∀ x, x ∈ U x) :
    (_root_.Opens.grothendieckTopology X).CoversTop U := by
  intro W
  change ∀ x ∈ W, ∃ (V : X.Opens) (f : V ⟶ W), _ ∧ x ∈ V
  intro x hxW
  exact ⟨W ⊓ U x, homOfLE inf_le_left, ⟨x, ⟨homOfLE inf_le_right⟩⟩, ⟨hxW,hx x⟩⟩

private def localFramesData {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      ∃ ξ : Γ(M,U), Scheme.Modules.IsFrameOn ξ U) :
    SheafOfModules.QuasicoherentData.{u,u,u,u} M := by
  classical
  choose U hx ξ hξ using hM
  exact {
    I := X
    X := U
    coversTop := coversTop_of_pointwise U hx
    presentation x := SheafOfModules.Presentation.of_isIso.{u,u,u}
      (frameOverIsoUnit (ξ x) (hξ x)).inv
      (presentationUnit (R := X.ringCatSheaf.over (U x))) }

private instance localFramesData_finite {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      ∃ ξ : Γ(M,U), Scheme.Modules.IsFrameOn ξ U) :
    (localFramesData M hM).IsFinitePresentation where
  isFinite_presentation x := by
    dsimp [localFramesData]
    infer_instance

theorem isQuasicoherent_of_localFrames {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      ∃ ξ : Γ(M,U), Scheme.Modules.IsFrameOn ξ U) :
    M.IsQuasicoherent := (localFramesData M hM).isQuasicoherent

theorem isFinitePresentation_of_localFrames {X : Scheme.{u}} (M : X.Modules)
    (hM : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      ∃ ξ : Γ(M,U), Scheme.Modules.IsFrameOn ξ U) :
    SheafOfModules.IsFinitePresentation.{u,u,u} M := by
  constructor
  exact ⟨localFramesData M hM, inferInstance⟩

end VasiuICM.LocalFrames
#print axioms VasiuICM.LocalFrames.frameOverIsoUnit
#print axioms VasiuICM.LocalFrames.isQuasicoherent_of_localFrames
#print axioms VasiuICM.LocalFrames.isFinitePresentation_of_localFrames
