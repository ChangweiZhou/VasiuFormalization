/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New evaluation of the actual translation comparison at the identity section.
Uses the selected canonical-map and group-law producers from
anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicTranslationDifferentialComparison

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- The actual unit section of the original relative group law. -/
def identitySection : Spec (CommRingCat.of R) ⟶ G := (LG.one (𝟙 _)).1

@[simp] theorem identitySection_comp : LG.identitySection ≫ g = 𝟙 _ :=
  (LG.one (𝟙 _)).2

/-- The identity-fibre sheaf is defined over Spec R. No freeness assertion
is made here over an arbitrary commutative base. -/
def identityDifferentials : (Spec (CommRingCat.of R)).Modules :=
  (Scheme.Modules.pullback LG.identitySection).obj g.kaehler

variable {B : Type u} [CommRing B] [Algebra R B]

theorem one_eq_base_comp_identitySection :
    (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).1 =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ LG.identitySection := by
  have h := LG.one_natural (𝟙 (Spec (CommRingCat.of R)))
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (Spec.map (CommRingCat.ofHom (algebraMap R B))) (Category.comp_id _)
  exact (congrArg Subtype.val h).symm

/-- Evaluate the variable group coordinate at the genuine identity point,
retaining the original affine parameter b. -/
def identityEvaluation :
    Spec (CommRingCat.of B) ⟶
      pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.lift (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).1
    (𝟙 _) (by simpa using! (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).2)

@[simp] theorem identityEvaluation_fst :
    LG.identityEvaluation (B := B) ≫
        pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).1 :=
  pullback.lift_fst _ _ _

@[simp] theorem identityEvaluation_snd :
    LG.identityEvaluation (B := B) ≫
        pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem identityEvaluation_fst_eq :
    LG.identityEvaluation (B := B) ≫
        pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ LG.identitySection := by
  rw [identityEvaluation_fst, one_eq_base_comp_identitySection]

variable (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

theorem identityEvaluation_translationChart :
    LG.identityEvaluation (B := B) ≫ LG.translationChart a =
      pullback.lift a.1
        (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).1
        (a.2.trans (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))).2.symm) := by
  apply pullback.hom_ext
  · rw [Category.assoc, translationChart_fst, ← Category.assoc,
      identityEvaluation_snd, Category.id_comp, pullback.lift_fst]
  · rw [Category.assoc, translationChart_snd, identityEvaluation_fst,
      pullback.lift_snd]

/-- Multiplication by the actual identity proves the required endpoint
equality. It is not an identification assumed of the differential sheaf. -/
theorem identityEvaluation_translatedProjection :
    LG.identityEvaluation (B := B) ≫ LG.translatedProjection a = a.1 := by
  rw [translatedProjection, ← Category.assoc, identityEvaluation_translationChart,
    LG.lift_comp_multiplication (Spec.map (CommRingCat.ofHom (algebraMap R B))) a
      (LG.one (Spec.map (CommRingCat.ofHom (algebraMap R B)))), LG.mul_one]

/-- On every actual affine parameter chart a, evaluate the previously
constructed translation isomorphism at the unit. This produces the local
identity-fibre trivialization without assuming a frame or a trivialization.
The target is the pullback of the actual identity-fibre sheaf. -/
def identityDifferentialComparisonIso [SmoothOfRelativeDimension 1 g] :
    (Scheme.Modules.pullback a.1).obj g.kaehler ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R B)))).obj
        LG.identityDifferentials :=
  ((Scheme.Modules.pullbackCongr (LG.identityEvaluation_translatedProjection a)).app
      g.kaehler).symm ≪≫
    ((Scheme.Modules.pullbackComp (LG.identityEvaluation (B := B))
      (LG.translatedProjection a)).app g.kaehler).symm ≪≫
    (Scheme.Modules.pullback (LG.identityEvaluation (B := B))).mapIso
      (LG.translationDifferentialIso a) ≪≫
    (Scheme.Modules.pullbackComp (LG.identityEvaluation (B := B))
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).app g.kaehler ≪≫
    (Scheme.Modules.pullbackCongr (LG.identityEvaluation_fst_eq (B := B))).app
      g.kaehler ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      LG.identitySection).app g.kaehler).symm

/-- The local identity-fibre comparison is exactly the pullback of the
constructed translation comparison, with canonical coherence transports. -/
theorem identityDifferentialComparisonIso_hom [SmoothOfRelativeDimension 1 g] :
    (LG.identityDifferentialComparisonIso a).hom =
      (Scheme.Modules.pullbackCongr (LG.identityEvaluation_translatedProjection a)).inv.app
          g.kaehler ≫
        (Scheme.Modules.pullbackComp (LG.identityEvaluation (B := B))
          (LG.translatedProjection a)).inv.app g.kaehler ≫
        (Scheme.Modules.pullback (LG.identityEvaluation (B := B))).map
          (LG.translationDifferentialIso a).hom ≫
        (Scheme.Modules.pullbackComp (LG.identityEvaluation (B := B))
          (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).hom.app
          g.kaehler ≫
        (Scheme.Modules.pullbackCongr (LG.identityEvaluation_fst_eq (B := B))).hom.app
          g.kaehler ≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap R B)))
          LG.identitySection).inv.app g.kaehler := rfl

end GoodReductionJacobian.RelativeGroupLaw

end
