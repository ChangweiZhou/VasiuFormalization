import RequestProject.Conditional.FullPrimeToPQuasiCompact
import RequestProject.Foundations.RelativeNormalizationAffineTransitionLimit

/-!
# Relative normalization of the actual full prime-to-p model

The full model in `FullPrimeToPICM` is an actual inverse limit of its finite
quotients. Its finite-level source data already include smoothness and finite
étale surjective transitions. We apply the affine-transition limit theorem
to these actual quotients and their actual projections.

This proof uses neither smoothness of the full model nor the weaker
`FiniteEtaleTower` witness. In particular, it retains the actual finiteness
proofs supplied by `isSmoothTower.finite` rather than asking a caller for a
new affine-transition or normalization assumption.

The source clauses are [Va3, 3.2.3 2)] and their already-constructed actual
limit in `FullPrimeToPQuasiCompact`. The base remains the original fixed
integrally closed domain `O` throughout.

Source draft pending focused Lean verification. This theorem does not by
itself identify another all-level carrier with this actual full model.
-/

noncomputable section

namespace VasiuICM.FullHeckeICM.FullPrimeToPICM

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel
open VasiuICM.RelativeNormalizationAffineTransitionLimit
open VasiuICM.GenericFibreNormalization

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
  {T : HealthyRegularTestClass O}

/-- The actual full prime-to-p model is its own relative normalization in
its actual generic fibre. Smoothness is used only for the finite quotients;
affineness of the transitions is derived from their source-supported
finiteness. No new geometric assumption is imposed on `X`. -/
theorem model_isNormalizationInGenericFibre (X : FullPrimeToPICM Γ O T) :
    letI : QuasiCompact (genericFibreProj X.modelStructure) := by
      letI := genericInclusion_quasiCompact O
      change QuasiCompact (pullback.fst X.modelStructure (genericInclusion O))
      infer_instance
    letI : QuasiSeparated (genericFibreProj X.modelStructure) := by
      letI := genericInclusion_quasiSeparated O
      change QuasiSeparated (pullback.fst X.modelStructure (genericInclusion O))
      infer_instance
    SchemeNormalization.IsNormalizationOfIn
      (genericFibreProj X.modelStructure) (𝟙 X.model) := by
  classical
  haveI : Nonempty X.BelowBaseLevel := ⟨⟨X.baseLevel, le_rfl⟩⟩
  haveI : IsCodirectedOrder X.BelowBaseLevel := by
    refine ⟨fun i j => ?_⟩
    refine ⟨⟨i.1.inf j.1, (CompactOpenSubgroup.inf_le_left _ _).trans i.2⟩, ?_, ?_⟩
    · exact CompactOpenSubgroup.inf_le_left _ _
    · exact CompactOpenSubgroup.inf_le_right _ _
  -- `BelowBaseLevel` is ordered by inclusion. Its order dual is the
  -- directed refinement index used by the affine-transition theorem.
  let F : (X.BelowBaseLevelᵒᵈ)ᵒᵖ ⥤ X.BelowBaseLevel :=
    (orderDualEquivalence X.BelowBaseLevelᵒᵈ).inverse
  let D : (X.BelowBaseLevelᵒᵈ)ᵒᵖ ⥤ Scheme.{0} := F ⋙ X.levelDiagram
  let c : Cone D := X.levelCone.whisker F
  haveI : F.Initial := by dsimp [F]; infer_instance
  have hc : IsLimit c :=
    (Functor.Initial.isLimitWhiskerEquiv F X.levelCone).symm X.isLimitLevelCone
  let t : D ⟶ (Functor.const (X.BelowBaseLevelᵒᵈ)ᵒᵖ).obj (baseScheme O) :=
    { app i := (X.levels (F.obj i).1).structMor
      naturality i j f := by
        change X.levels.transition (leOfHom (F.map f)) ≫
          (X.levels (F.obj j).1).structMor =
          (X.levels (F.obj i).1).structMor ≫ 𝟙 _
        simpa using! X.levels.transition_structMor (leOfHom (F.map f)) }
  have hq (i : (X.BelowBaseLevelᵒᵈ)ᵒᵖ) :
      c.π.app i ≫ t.app i = X.modelStructure :=
    (X.levels (F.obj i).1).proj_structMor
  haveI : ∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f) := by
    intro i j f
    haveI : IsFinite (X.levels.transition (leOfHom (F.map f))) :=
      X.isSmoothTower.finite (leOfHom (F.map f)) (F.obj j).2
    exact inferInstanceAs (IsAffineHom (X.levels.transition (leOfHom (F.map f))))
  apply genericFibreProj_isNormalization_id_of_affineTransitions
    D t c X.modelStructure hq hc
  · intro i
    exact X.isSmoothTower.smooth (F.obj i).2
  · intro i j f
    haveI : Etale (X.levels.transition (leOfHom (F.map f))) :=
      X.isSmoothTower.etale (leOfHom (F.map f)) (F.obj j).2
    exact inferInstanceAs (Flat (X.levels.transition (leOfHom (F.map f))))
  · intro i j f
    exact X.isSmoothTower.surjective (leOfHom (F.map f)) (F.obj j).2

end VasiuICM.FullHeckeICM.FullPrimeToPICM

#print axioms VasiuICM.FullHeckeICM.FullPrimeToPICM.model_isNormalizationInGenericFibre
