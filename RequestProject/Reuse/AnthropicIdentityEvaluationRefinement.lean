/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New identity-evaluation refinement geometry on the original group carrier.
Uses the accepted producers selected from anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicIdentityDifferentialComparison

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace GoodReductionJacobian.RelativeGroupLaw

open AnthropicKaehlerComparison

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- The original group-law unit is compatible with the actual scalar tower. -/
theorem refinedTranslationPoint_one :
    refinedTranslationPoint (C := C)
        (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))) =
      LG.one (Spec.map (CommRingCat.ofHom (algebraMap R C))) :=
  LG.one_natural
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (Spec.map (CommRingCat.ofHom (algebraMap R C)))
    (Spec.map (CommRingCat.ofHom (algebraMap B C))) specMap_algebraMap_comp

/-- Identity evaluation commutes with affine parameter refinement. This is
the actual geometric square required when restricting the identity-fibre
comparison; no compatibility datum is supplied by the caller. -/
@[reassoc] theorem identityEvaluation_refinement :
    LG.identityEvaluation (B := C) ≫
        translationRefinement (g := g) (B := B) (C := C) =
      Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫ LG.identityEvaluation (B := B) := by
  apply pullback.hom_ext
  · rw [Category.assoc, translationRefinement_fst,
      Category.assoc, identityEvaluation_fst, identityEvaluation_fst]
    exact (congrArg Subtype.val (LG.refinedTranslationPoint_one (B := B) (C := C))).symm
  · rw [Category.assoc, translationRefinement_snd, ← Category.assoc,
      identityEvaluation_snd, Category.id_comp,
      Category.assoc, identityEvaluation_snd, Category.comp_id]

end GoodReductionJacobian.RelativeGroupLaw

end
