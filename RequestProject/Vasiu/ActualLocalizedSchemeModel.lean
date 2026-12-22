import RequestProject.Vasiu.ActualLocalizedFiniteCover
import RequestProject.Reuse.ActualStageAtlasIntersectionPushout
import RequestProject.Reuse.ActualStageAtlasBaseChange
import RequestProject.Reuse.ActualStageAtlasFinitePresentation
import RequestProject.Reuse.ActualStageAtlasSeparated

/-! One-principal localized atlas gluing, using unchanged generic
geometry. Faithful flatness of the literal later-localized-stage map is the
ONLY local premise; the actual original-index terminal produces it separately.
No properness, smoothness, group law, purity, or healthy extension is asserted. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

 theorem exists_actualLocalized_schemeModel_of_faithful
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    (P : ProducedLocalizedFiniteAtlas R i s A)
    (hfaithful :
      letI := actualLocalizedLaterFullAlgebra R i s P.model.modelStage P.model.refinement
      Module.FaithfullyFlat
        (actualLocalizedLaterRing R i s P.model.modelStage P.model.refinement)
        (actualLocalizedFullRing R i s)) :
    ∃ (X : Scheme)
      (f : X ⟶ Spec (.of (actualLocalizedLaterRing R i s P.model.modelStage P.model.refinement)))
      (e : pullback f (Spec.map (CommRingCat.ofHom
        (actualLocalizedLaterToFull R i s P.model.modelStage P.model.refinement))) ≅ A.carrier),
      IsSeparated f ∧ LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f ∧
      e.inv ≫ pullback.snd _ _ = A.hom := by
  classical
  let L := P.labels
  let M := P.model
  letI localizedSchemeModelRings := M.ring
  letI localizedSchemeModelAlgebras := M.algebra
  letI localizedSchemeModelFP := M.finitePresentation
  letI localizedSchemeModelFinite : Finite L.cover.I₀ := L.finite_chartIndex
  letI localizedSchemeModelGround :=
    actualLocalizedLaterFullAlgebra R i s M.modelStage M.refinement
  letI localizedSchemeModelFaithful : Module.FaithfullyFlat
      (actualLocalizedLaterRing R i s M.modelStage M.refinement)
      (actualLocalizedFullRing R i s) := hfaithful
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
  exact ⟨G.glued,f,e,
    F.stageAtlasStructure_isSeparated c p t hp ht ho hP,
    F.stageAtlasStructure_locallyOfFinitePresentation c p t hp ht ho hP,
    F.stageAtlasStructure_quasiCompact c p t hp ht ho hP,
    F.stageAtlasStructure_quasiSeparated c p t hp ht ho hP,hground⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_actualLocalized_schemeModel_of_faithful
