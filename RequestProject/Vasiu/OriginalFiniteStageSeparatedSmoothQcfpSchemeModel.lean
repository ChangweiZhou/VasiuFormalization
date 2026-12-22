import RequestProject.Vasiu.OriginalStageAtlasFinitePresentation
import RequestProject.Vasiu.OriginalCoveredSeparatedMixedGluingModelProducer
import RequestProject.Vasiu.OriginalStageAtlasSeparated
import RequestProject.Vasiu.OriginalStageGluedBaseChangeIso
import RequestProject.Vasiu.OriginalMixedStageChartsRelativeDimension
import RequestProject.Vasiu.OriginalStageAtlasRelativeDimension

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine noetherian finite coefficient-stage scheme model with actual
smooth relative dimension ONE, original base-change comparison, and exact
structural compatibility. Properness and group structure remain open. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- No noetherianity assumption on R and no supplied model or comparison. -/
theorem exists_finiteStage_separated_smooth_relativeOne_qcfp_scheme_model [SmoothOfRelativeDimension 1 A.hom] :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      ∃ D : Subalgebra R0 R, D.FG ∧ IsNoetherianRing D ∧
        ∃ G : Scheme.GlueData, Finite G.J ∧ (∀ i : G.J, IsAffine (G.U i)) ∧
          ∃ p0 : G.glued ⟶ Spec (.of D),
            SmoothOfRelativeDimension 1 p0 ∧
            LocallyOfFinitePresentation p0 ∧ QuasiCompact p0 ∧ QuasiSeparated p0 ∧ IsSeparated p0 ∧
            ∃ e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier,
              e.inv ≫ pullback.snd _ _ = A.hom := by
  classical
  obtain ⟨s,U,hcover,P,σ,hσ,R0,hR0,hN,M,D,hD,hDn,hsm,hrel,F,hO,hP,hcertcover,hdiag⟩ :=
    A.exists_tripleRefinedAtlas_covered_separated_mixed_gluing_models
  let c (i : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) := .inl (.inl (.inl i))
  let p (i j : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) :=
    .inl (.inl (.inr (.inl (i,j))))
  let t (i j k : s) : (A.TripleRefinedAtlasIndex U P) ⊕ (Σ j, σ j) := .inl (.inr (i,j,k))
  let L := A.mixedStandardPrincipalFamily (A.tripleRefinedAtlasFamily U P) σ
  have hp (i j : s) : (L (p i j)).1 = (L (c i)).1 ⊓ (L (c j)).1 := rfl
  have ht (i j k : s) : (L (t i j k)).1 = (L (p i j)).1 ⊓ (L (p i k)).1 := rfl
  have ho (i j : s) : IsOpenImmersion
      (F.stageSpecRestriction (c i) (p i j) ((hp i j).le.trans inf_le_left)) :=
    hO ⟨(c i,p i j),inf_le_left⟩
  have hpush (i j k : s) : IsPushout
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i j),((hp i j).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(c i,p i k),((hp i k).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i j,t i j k),((ht i j k).le.trans inf_le_left)⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(p i k,t i j k),((ht i j k).le.trans inf_le_right)⟩).toRingHom) :=
    hP ⟨(c i,p i j,p i k,t i j k),inf_le_left,inf_le_left,inf_le_left,inf_le_right,rfl⟩
  let G := F.stageAtlasGlueData c p t hp ht ho hpush
  let p0 := F.stageAtlasStructure c p t hp ht ho hpush
  obtain ⟨e,_,he⟩ := F.exists_stageGluedBaseChangeIso c p t hp ht ho hpush hcover
  have hcharts (i : s) : SmoothOfRelativeDimension 1 (F.stageSpecStructure (c i)) := by
    exact A.mixedStageCharts_smooth_relativeDimension (A.tripleRefinedAtlasFamily U P) σ
      1 M D F.toFiniteAffineRestrictionMapData hcertcover hrel (.inl (.inl i))
  have hp0 : SmoothOfRelativeDimension 1 p0 :=
    F.stageAtlasStructure_smooth_relativeDimension c p t hp ht ho hpush 1 hcharts
  have hfp : LocallyOfFinitePresentation p0 :=
    F.stageAtlasStructure_locallyOfFinitePresentation c p t hp ht ho hpush
  have hqc : QuasiCompact p0 :=
    F.stageAtlasStructure_quasiCompact c p t hp ht ho hpush
  have hqs : QuasiSeparated p0 :=
    F.stageAtlasStructure_quasiSeparated c p t hp ht ho hpush
  have hsep : IsSeparated p0 := by
    apply F.stageAtlasStructure_isSeparated_of_pairSurjective c p t hp ht ho hpush
    intro i j
    exact hdiag (c i) (c j) (p i j) (hp i j)
  refine ⟨R0,hR0,hN,D,hD,hDn,G,?_,?_,p0,hp0,hfp,hqc,hqs,hsep,e,he⟩
  · change Finite s
    infer_instance
  · intro i
    change IsAffine (Spec (.of (M.stageRing D (c i))))
    infer_instance

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_finiteStage_separated_smooth_relativeOne_qcfp_scheme_model
