/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New assembly of the actual Kähler base-change and group-shear producers
adapted from anthropics/fermats-last-theorem at
6e837e75355538c7f80bab5b956861e86c4eacc2.
The original group scheme G and its relative group law are retained.
No differential frame, differential isomorphism, or cocycle is assumed.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicKaehlerBaseChange
import RequestProject.Reuse.AnthropicRelativeGroupLawPullback

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- Multiplication on the original group-scheme carrier. -/
def multiplication : pullback g g ⟶ G :=
  (LG.mul (pullback.fst g g ≫ g)
    ⟨pullback.fst g g, rfl⟩
    ⟨pullback.snd g g, pullback.condition.symm⟩).1

variable (a : SchemeHomOver
  (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

/-- The affine restriction of the original product: (y,b) ↦ (a(b),y).
Its source is the ordinary base change of the original carrier G. -/
def translationChart (_LG : RelativeGroupLaw R g)
    (a : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g) :
    pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ pullback g g :=
  pullback.lift
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ a.1)
    (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (by rw [Category.assoc, a.2]; exact pullback.condition.symm)

@[simp] theorem translationChart_fst :
    LG.translationChart a ≫ pullback.fst g g =
      pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫ a.1 :=
  pullback.lift_fst _ _ _

@[simp] theorem translationChart_snd :
    LG.translationChart a ≫ pullback.snd g g =
      pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.lift_snd _ _ _

/-- Multiplication by the affine point a, followed by the projection to G. -/
def translatedProjection :
    pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶ G :=
  LG.translationChart a ≫ LG.multiplication

/-- Restrict the ordinary product square along the actual affine point a. -/
theorem isPullback_translationChart :
    IsPullback (LG.translationChart a)
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.fst g g) a.1 := by
  have houter : IsPullback
      (LG.translationChart a ≫ pullback.snd g g)
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      g (a.1 ≫ g) := by
    simpa only [translationChart_snd, a.2] using!
      (IsPullback.of_hasPullback g
        (Spec.map (CommRingCat.ofHom (algebraMap R B))))
  exact houter.of_right (LG.translationChart_fst a)
    (IsPullback.of_hasPullback g g).flip

/-- The translated projection is cartesian because the genuine shear square
is cartesian. This is the geometric input to the differential isomorphism. -/
theorem isPullback_translatedProjection :
    IsPullback (LG.translatedProjection a)
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      g (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  have h := (LG.isPullback_translationChart a).paste_horiz LG.isPullback_mul_fst
  simpa only [translatedProjection, multiplication, a.2] using! h

/-- On every affine base chart, translation transports the actual relative
Kähler module. Both maps are constructed from their cartesian squares and
smooth relative dimension one; the common target is the actual Kähler module
of the projection to Spec B. -/
def translationDifferentialIso [SmoothOfRelativeDimension 1 g] :
    (Scheme.Modules.pullback (LG.translatedProjection a)).obj g.kaehler ≅
      (Scheme.Modules.pullback
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))).obj
        g.kaehler :=
  (Scheme.Hom.kaehlerPullbackIsoOfSmoothDimensionOne g
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (LG.translatedProjection a) (LG.isPullback_translatedProjection a)) ≪≫
  (Scheme.Hom.kaehlerPullbackIsoOfSmoothDimensionOne g
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (IsPullback.of_hasPullback g
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))).symm

/-- The comparison uses precisely the saved canonical differential maps. -/
theorem translationDifferentialIso_hom [SmoothOfRelativeDimension 1 g] :
    (LG.translationDifferentialIso a).hom =
      Scheme.Hom.kaehlerPullbackMap g
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translatedProjection a) (LG.isPullback_translatedProjection a).w ≫
      (Scheme.Hom.kaehlerPullbackIsoOfSmoothDimensionOne g
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (IsPullback.of_hasPullback g
          (Spec.map (CommRingCat.ofHom (algebraMap R B))))).inv := rfl

/-- Postcomposing with ordinary base change recovers the canonical translated
differential, rather than an unspecified isomorphism of line bundles. -/
@[reassoc] theorem translationDifferentialIso_hom_comp [SmoothOfRelativeDimension 1 g] :
    (LG.translationDifferentialIso a).hom ≫
      Scheme.Hom.kaehlerPullbackMap g
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (IsPullback.of_hasPullback g
          (Spec.map (CommRingCat.ofHom (algebraMap R B)))).w =
      Scheme.Hom.kaehlerPullbackMap g
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translatedProjection a) (LG.isPullback_translatedProjection a).w := by
  change (_ ≪≫ _).hom ≫
    (Scheme.Hom.kaehlerPullbackIsoOfSmoothDimensionOne g
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (IsPullback.of_hasPullback g
        (Spec.map (CommRingCat.ofHom (algebraMap R B))))).hom = _
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

end GoodReductionJacobian.RelativeGroupLaw

end
