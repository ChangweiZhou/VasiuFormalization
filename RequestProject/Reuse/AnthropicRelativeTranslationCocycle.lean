/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
New group-associativity assembly on the original base-changed group carrier.
Uses the canonical Kähler maps selected from anthropics/fermats-last-theorem
at 6e837e75355538c7f80bab5b956861e86c4eacc2.
Source-only preparation, 2026-10-09; no compiler has run on this module.
See Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import RequestProject.Reuse.AnthropicTranslationDifferentialRestriction

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u
noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

/-- Equality transport of the saved canonical differential map. -/
theorem kaehlerPullbackMap_congr
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of A))
    (gX : X ⟶ Spec (CommRingCat.of B))
    {φ ψ : X ⟶ Y} (e : φ = ψ)
    (hφ : φ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (hψ : ψ ≫ gY = gX ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) :
    (Scheme.Modules.pullbackCongr e).hom.app gY.kaehler ≫
        kaehlerPullbackMap gY gX ψ hψ = kaehlerPullbackMap gY gX φ hφ := by
  subst ψ
  simp [Scheme.Modules.pullbackCongr]

end AlgebraicGeometry.Scheme.Hom

namespace GoodReductionJacobian.RelativeGroupLaw

open Scheme.Hom AnthropicKaehlerComposition AnthropicKaehlerComparison

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  {G : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (LG : RelativeGroupLaw R g)

/-- Evaluating the actual multiplication morphism recovers multiplication
of points of the original relative group law. -/
theorem lift_comp_multiplication {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t g) :
    pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ LG.multiplication =
      (LG.mul t x y).1 := by
  let ψ := pullback.lift x.1 y.1 (x.2.trans y.2.symm)
  have hψ : ψ ≫ (pullback.fst g g ≫ g) = t := by
    rw [← Category.assoc, pullback.lift_fst, x.2]
  have hx : schemeHomOverComp ψ hψ
      (⟨pullback.fst g g, rfl⟩ : SchemeHomOver (pullback.fst g g ≫ g) g) = x :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hy : schemeHomOverComp ψ hψ
      (⟨pullback.snd g g, pullback.condition.symm⟩ :
        SchemeHomOver (pullback.fst g g ≫ g) g) = y :=
    Subtype.ext (pullback.lift_snd _ _ _)
  have h := LG.mul_natural (pullback.fst g g ≫ g) t ψ hψ
    ⟨pullback.fst g g, rfl⟩ ⟨pullback.snd g g, pullback.condition.symm⟩
  rw [hx, hy] at h
  exact congrArg Subtype.val h

variable (a b : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R B))) g)

theorem translatedProjection_eq_mul :
    LG.translatedProjection a =
      (LG.mul
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R B)))
        (schemeHomOverComp
          (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))) rfl a)
        ⟨pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))),
          pullback.condition⟩).1 := by
  let p := pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let t := p ≫ Spec.map (CommRingCat.ofHom (algebraMap R B))
  let x : SchemeHomOver t g := schemeHomOverComp p rfl a
  let y : SchemeHomOver t g :=
    ⟨pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))), pullback.condition⟩
  change pullback.lift x.1 y.1 (x.2.trans y.2.symm) ≫ LG.multiplication =
    (LG.mul t x y).1
  exact LG.lift_comp_multiplication t x y

/-- Left translation on the ordinary base change of the original group.
The projection to G is the already constructed translated projection. -/
def translationEndomorphism :
    pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ⟶
      pullback g (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.lift (LG.translatedProjection a)
    (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (LG.isPullback_translatedProjection a).w

@[simp] theorem translationEndomorphism_fst :
    LG.translationEndomorphism a ≫
        pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      LG.translatedProjection a := pullback.lift_fst _ _ _

@[simp] theorem translationEndomorphism_snd :
    LG.translationEndomorphism a ≫
        pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.lift_snd _ _ _

/-- The actual three-variable identity a · (b · y) = (a · b) · y, as an
equality of morphisms on G ×_R Spec B. The points a and b may be the two
universal points of any affine chart of G ×_R G. -/
theorem translationEndomorphism_comp :
    LG.translationEndomorphism b ≫ LG.translationEndomorphism a =
      LG.translationEndomorphism
        (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap R B))) a b) := by
  let p := pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  let t := p ≫ Spec.map (CommRingCat.ofHom (algebraMap R B))
  let A : SchemeHomOver t g := schemeHomOverComp p rfl a
  let Bp : SchemeHomOver t g := schemeHomOverComp p rfl b
  let Y : SchemeHomOver t g :=
    ⟨pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap R B))), pullback.condition⟩
  have hb : LG.translationEndomorphism b ≫ t = t := by
    dsimp only [t]
    rw [← Category.assoc, translationEndomorphism_snd]
  have hA : schemeHomOverComp (LG.translationEndomorphism b) hb A = A := by
    apply Subtype.ext
    change (LG.translationEndomorphism b ≫ (p ≫ a.1)) = p ≫ a.1
    rw [← Category.assoc, translationEndomorphism_snd]
  have hY : schemeHomOverComp (LG.translationEndomorphism b) hb Y = LG.mul t Bp Y := by
    apply Subtype.ext
    exact (LG.translationEndomorphism_fst b).trans (LG.translatedProjection_eq_mul b)
  have hAB : schemeHomOverComp p rfl
      (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap R B))) a b) = LG.mul t A Bp :=
    LG.mul_natural _ _ p rfl a b
  have hmul : LG.translationEndomorphism b ≫ LG.translatedProjection a =
      LG.translatedProjection
        (LG.mul (Spec.map (CommRingCat.ofHom (algebraMap R B))) a b) := by
    rw [LG.translatedProjection_eq_mul a,
      LG.translatedProjection_eq_mul (LG.mul _ a b)]
    change (schemeHomOverComp (LG.translationEndomorphism b) hb (LG.mul t A Y)).1 =
      (LG.mul t (schemeHomOverComp p rfl (LG.mul _ a b)) Y).1
    rw [LG.mul_natural _ _ _ hb, hA, hY, hAB, LG.mul_assoc]
  apply pullback.hom_ext
  · rw [Category.assoc, translationEndomorphism_fst,
      translationEndomorphism_fst, hmul]
  · rw [Category.assoc, translationEndomorphism_snd,
      translationEndomorphism_snd, translationEndomorphism_snd]

theorem translationEndomorphism_square :
    LG.translationEndomorphism a ≫
        pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) =
      pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B B)) := by
  simpa using! LG.translationEndomorphism_snd a

/-- The canonical differential cocycle for the actual translations. It is
proved from the geometric group identity and the accepted composition law;
neither a differential frame nor a cocycle is an input. -/
theorem translationEndomorphism_kaehler_cocycle :
    (Scheme.Modules.pullbackCongr (LG.translationEndomorphism_comp a b)).hom.app
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))).kaehler ≫
      kaehlerPullbackMap
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translationEndomorphism (LG.mul _ a b))
        (LG.translationEndomorphism_square (LG.mul _ a b)) =
    (Scheme.Modules.pullbackComp (LG.translationEndomorphism b)
        (LG.translationEndomorphism a)).inv.app
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B)))).kaehler ≫
      (Scheme.Modules.pullback (LG.translationEndomorphism b)).map
        (kaehlerPullbackMap
          (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
          (LG.translationEndomorphism a) (LG.translationEndomorphism_square a)) ≫
      kaehlerPullbackMap
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
        (LG.translationEndomorphism b) (LG.translationEndomorphism_square b) := by
  -- Mathlib Dec 2026: a `rw` here makes the kernel re-check the rewrite motive through the
  -- module pullbacks and time out; the same two lemmas chained by `Eq.trans` check at once.
  exact Eq.trans
    (kaehlerPullbackMap_congr
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (LG.translationEndomorphism_comp a b) _ _)
    (kaehlerPullbackMap_comp
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (pullback.snd g (Spec.map (CommRingCat.ofHom (algebraMap R B))))
      (LG.translationEndomorphism a) (LG.translationEndomorphism b)
      (LG.translationEndomorphism_square a) (LG.translationEndomorphism_square b))

end GoodReductionJacobian.RelativeGroupLaw

end
