import RequestProject.Vasiu.OriginalActualStageSchemeModel
import RequestProject.Reuse.ActualStageAtlasSeparated
import RequestProject.Reuse.FaithfulAffineBaseProperness

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Strengthening of the original actual-stage construction: SAME chosen
stage, SAME glued scheme, SAME base map and comparison; adds properness only.
No smoothness, group law, abelian-scheme descent, or purity assertion. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

/-- Every actual abelian scheme over the original full ring has a scheme
model at a genuine original stage above any prescribed stage. The comparison
is an isomorphism of the literal pullback and retains the structural leg. -/
theorem exists_originalActualStage_properSchemeModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) :
    ∃ j : ThreeDivisibleUnitDrinfeldLevel R, i ≤ j ∧
      ∃ (X : Scheme) (f : X ⟶ Spec (.of (actualStageRing R j)))
        (e : pullback f (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j))) ≅ A.carrier),
        IsProper f ∧ LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f ∧
        e.inv ≫ pullback.snd _ _ = A.hom := by
  classical
  let L := AbelianSchemeCore.originalActualAtlasFiniteLabels A
  obtain ⟨M⟩ := finite_actualAtlas_ringDiagram R i A L.size L.W
  letI := M.ring
  letI := M.algebra
  letI := M.finitePresentation
  letI : Finite L.cover.I₀ := L.finite_chartIndex
  letI := actualStageFullAlgebra R M.stage
  letI : Module.FaithfullyFlat (actualStageRing R M.stage)
      (originalPrescribedDrinfeldLimitRing R) := actualStageGround_faithfullyFlat R M.stage
  let F := M.diagram
  let c := L.chartLabel
  let p := L.pairLabel
  let t := L.tripleLabel
  have hp (x y : L.cover.I₀) : (L.W (p x y)).1 =
      (L.W (c x)).1 ⊓ (L.W (c y)).1 := by
    simp only [p,c,L.pairLabel_readback,L.chartLabel_readback]
  have ht (x y z : L.cover.I₀) : (L.W (t x y z)).1 =
      (L.W (p x y)).1 ⊓ (L.W (p x z)).1 := by
    simpa only [t,p,L.pairLabel_readback] using! L.tripleLabel_gluing_readback x y z
  have ho (x y : L.cover.I₀) : IsOpenImmersion
      (F.stageSpecRestriction (c x) (p x y) ((hp x y).le.trans inf_le_left)) :=
    F.stageSpecRestriction_isOpenImmersion _ _ _
  have hP (x y z : L.cover.I₀) : IsPushout
      (CommRingCat.ofHom (F.stageRestriction
        ⟨(c x,p x y),(hp x y).le.trans inf_le_left⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction
        ⟨(c x,p x z),(hp x z).le.trans inf_le_left⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction
        ⟨(p x y,t x y z),(ht x y z).le.trans inf_le_left⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction
        ⟨(p x z,t x y z),(ht x y z).le.trans inf_le_right⟩).toRingHom) :=
    F.stageIntersection_isPushout (c x) (p x y) (p x z) (t x y z)
      _ _ _ _ (ht x y z)
  have hcover : (⨆ x : L.cover.I₀, (L.W (c x)).1) = ⊤ := by
    simpa only [c,L.chartLabel_readback] using! L.chartOpen_iSup
  let G := F.stageAtlasGlueData c p t hp ht ho hP
  let f := F.stageAtlasStructure c p t hp ht ho hP
  obtain ⟨e,hcharts,hground⟩ :=
    F.exists_stageGluedBaseChangeIso c p t hp ht ho hP hcover
  letI : IsSeparated f := F.stageAtlasStructure_isSeparated c p t hp ht ho hP
  letI : LocallyOfFinitePresentation f :=
    F.stageAtlasStructure_locallyOfFinitePresentation c p t hp ht ho hP
  have hproper : IsProper f := proper_of_faithful_affine_abelian_baseChange f A e hground
  exact ⟨M.stage,M.above,G.glued,f,e,hproper,
    F.stageAtlasStructure_locallyOfFinitePresentation c p t hp ht ho hP,
    F.stageAtlasStructure_quasiCompact c p t hp ht ho hP,
    F.stageAtlasStructure_quasiSeparated c p t hp ht ho hP,hground⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_originalActualStage_properSchemeModel
