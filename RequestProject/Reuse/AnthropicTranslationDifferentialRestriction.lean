/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New affine-refinement assembly over the original group carrier, using the
canonical maps selected from anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerComparison
import RequestProject.Reuse.AnthropicRelativeGroupDifferential

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace AnthropicKaehlerComparison

/-- Equality transport for the canonical comparison. The pullback functor is
transported by Mathlib's equality isomorphism, with no chosen identification. -/
theorem comparisonIso_congr
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {Y Z : Scheme.{u}} (gZ : Z ⟶ Spec (CommRingCat.of A))
    (gY : Y ⟶ Spec (CommRingCat.of B))
    {p q p' q' : Y ⟶ Z} (ep : p = p') (eq : q = q')
    (hp : IsPullback p gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq : IsPullback q gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hp' : IsPullback p' gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    (hq' : IsPullback q' gY gZ (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    [SmoothOfRelativeDimension 1 gZ] :
    (Scheme.Modules.pullbackCongr ep).hom.app gZ.kaehler ≫
        (comparisonIso gZ gY p' q' hp' hq').hom =
      (comparisonIso gZ gY p q hp hq).hom ≫
        (Scheme.Modules.pullbackCongr eq).hom.app gZ.kaehler := by
  subst p'
  subst q'
  simp [Scheme.Modules.pullbackCongr]

end AnthropicKaehlerComparison

namespace GoodReductionJacobian.RelativeGroupLaw

open AnthropicKaehlerComparison

variable {R B C : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra B C] [Algebra R C] [IsScalarTower R B C]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- Restrict an actual affine parameter point along the given scalar tower. -/
def refinedTranslationPoint
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) g :=
  schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap B C)))
    specMap_algebraMap_comp a

/-- The actual refinement map between two ordinary base changes of G. -/
def translationRefinement :
    pullback g (Spec.map (CommRingCat.ofHom (algebraMap R C))) ⟶
      pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.lift
    (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B C)))
    (by rw [Category.assoc, specMap_algebraMap_comp]; exact pullback.condition)

@[simp] theorem translationRefinement_fst :
    translationRefinement (g := g) (B := B) (C := C) ≫
        pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R C))) :=
  pullback.lift_fst _ _ _

@[simp] theorem translationRefinement_snd :
    translationRefinement (g := g) (B := B) (C := C) ≫
        pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B C)) :=
  pullback.lift_snd _ _ _

/-- Cartesian refinement is proved from the two original pullback objects. -/
theorem isPullback_translationRefinement :
    IsPullback (translationRefinement (g := g) (B := B) (C := C))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (Spec.map (CommRingCat.ofHom (algebraMap B C))) := by
  have houter : IsPullback
      (translationRefinement (g := g) (B := B) (C := C) ≫
        pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
      g (Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
    simpa only [translationRefinement_fst, specMap_algebraMap_comp] using!
      IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap R C)))
  exact houter.of_right translationRefinement_snd
    (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))))

variable (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

theorem translationRefinement_chart :
    translationRefinement (g := g) (B := B) (C := C) ≫ LG.translationChart a =
      LG.translationChart (refinedTranslationPoint (C := C) a) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, translationChart_fst,
      refinedTranslationPoint, schemeHomOverComp_coe]
    rw [← Category.assoc, translationRefinement_snd, Category.assoc]
  · simp only [Category.assoc, translationChart_snd, translationRefinement_fst]

theorem translationRefinement_translatedProjection :
    translationRefinement (g := g) (B := B) (C := C) ≫ LG.translatedProjection a =
      LG.translatedProjection (refinedTranslationPoint (C := C) a) := by
  rw [translatedProjection, ← Category.assoc, translationRefinement_chart,
    translatedProjection]

/-- This is the previously constructed translation comparison, expressed by
the generic canonical-ratio producer. -/
theorem translationDifferentialIso_eq_comparisonIso [SmoothOfRelativeDimension 1 g] :
    LG.translationDifferentialIso a =
      comparisonIso g (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translatedProjection a)
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.isPullback_translatedProjection a)
        (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap R B)))) := rfl

/-- Actual translation comparisons agree under affine refinement, including
the precise pullback associators and equality transports. Hence restricting
two affine charts to an affine chart of their overlap gives the same map. -/
theorem translationDifferentialIso_refinement [SmoothOfRelativeDimension 1 g] :
    (Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (LG.translatedProjection a)).hom.app g.kaehler ≫
      (Scheme.Modules.pullbackCongr
        (LG.translationRefinement_translatedProjection (C := C) a)).hom.app g.kaehler ≫
      (LG.translationDifferentialIso (refinedTranslationPoint (C := C) a)).hom =
    (Scheme.Modules.pullback (translationRefinement (g := g) (B := B) (C := C))).map
        (LG.translationDifferentialIso a).hom ≫
      (Scheme.Modules.pullbackComp
        (translationRefinement (g := g) (B := B) (C := C))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).hom.app g.kaehler ≫
      (Scheme.Modules.pullbackCongr
        (translationRefinement_fst (g := g) (B := B) (C := C))).hom.app g.kaehler := by
  rw [LG.translationDifferentialIso_eq_comparisonIso,
    LG.translationDifferentialIso_eq_comparisonIso]
  rw [comparisonIso_congr g
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
    (LG.translationRefinement_translatedProjection (C := C) a)
    (translationRefinement_fst (g := g) (B := B) (C := C))
    (isPullback_comp _ _ _ _ _ (LG.isPullback_translatedProjection a)
      (isPullback_translationRefinement (g := g) (B := B) (C := C)))
    (isPullback_comp _ _ _ _ _
      (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (isPullback_translationRefinement (g := g) (B := B) (C := C)))]
  rw [← Category.assoc,
    comparisonIso_naturality g
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R C))))
      (LG.translatedProjection a)
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (translationRefinement (g := g) (B := B) (C := C))
      (LG.isPullback_translatedProjection a)
      (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (isPullback_translationRefinement (g := g) (B := B) (C := C)),
    Category.assoc]

end GoodReductionJacobian.RelativeGroupLaw

end
