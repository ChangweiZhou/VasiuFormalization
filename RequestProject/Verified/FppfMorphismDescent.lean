import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Limits
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-!
# Descent of morphisms along an **fppf** cover (no affineness of the cover)

`RequestProject/Verified/FpqcMorphismDescentGeneral.lean` proves descent of morphisms
into an arbitrary target along an **affine** flat surjective morphism.  The covers that
occur in the theory of vector extensions are *not* known to be affine: the projection
`E → A` of a Messing vector extension is only known to be flat, surjective and locally
of finite presentation (an fppf cover).

This file removes the affineness restriction, in the form in which the geometric
constructions of this project use it — the functor-of-points ("takes equal values on
points with the same image") form of the cocycle condition.

The route is the classical refinement argument (Stacks 022B / 023Q):

* an fppf morphism is open (`AlgebraicGeometry.Scheme.Hom.isOpenMap`), so the image of
  every affine open of the source is open in the target;
* over an affine (hence quasi-compact) base, finitely many affine opens of the source
  already cover the base; their disjoint union `W` is an *affine* scheme and `W → Y` is
  affine, flat and surjective;
* the affine-cover theorem `descendsMorphismsAlong_of_isAffineHom_of_general_target`
  applies to `W → Y`, and the resulting morphism is a descent of `g` because
  `Y' ×_Y W → Y'` is an epimorphism;
* for a general base the construction is carried out over each member of the affine
  open cover of `Y` and the pieces are glued (`Scheme.Cover.glueMorphisms`); they agree
  on overlaps because the overlaps are again dominated by `Y'`.

Main results: `VasiuICM.FpqcDescent.exists_affine_refinement_of_fppf`,
`VasiuICM.FpqcDescent.exists_descent_of_fppf_of_isAffine` and
`VasiuICM.FpqcDescent.exists_descent_of_fppf`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.FpqcDescent

/-- **Affine refinement of an fppf cover over an affine base.**

If `Y` is affine and `q : Y' ⟶ Y` is flat, surjective and locally of finite
presentation, then there is an *affine* scheme `W` with a morphism `v : W ⟶ Y'` such
that `v ≫ q : W ⟶ Y` is flat and surjective.  `W` is a finite disjoint union of affine
opens of `Y'`: finitely many of them already cover `Y`, because an fppf morphism is
open and an affine scheme is quasi-compact. -/
theorem exists_affine_refinement_of_fppf {Y' Y : Scheme.{u}} (q : Y' ⟶ Y) [IsAffine Y]
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] :
    ∃ (W : Scheme.{u}) (v : W ⟶ Y') (p : W ⟶ Y), IsAffine W ∧ Flat p ∧ Surjective p ∧
      v ≫ q = p := by
  classical
  have hopen : ∀ i : Y'.affineCover.I₀, IsOpen (Set.range (Y'.affineCover.f i ≫ q).base) :=
    fun i => (Scheme.Hom.isOpenMap (Y'.affineCover.f i ≫ q)).isOpen_range
  have hcov : (Set.univ : Set Y) ⊆ ⋃ i, Set.range (Y'.affineCover.f i ≫ q).base := by
    intro y _
    obtain ⟨y', hy'⟩ := (Surjective.surj (f := q)) y
    obtain ⟨i, x, hx⟩ := Y'.affineCover.exists_eq y'
    exact Set.mem_iUnion.2 ⟨i, x, by rw [Scheme.Hom.comp_apply, hx, hy']⟩
  obtain ⟨s, hs⟩ := (isCompact_univ (X := Y)).elim_finite_subcover
    (fun i : Y'.affineCover.I₀ => Set.range (Y'.affineCover.f i ≫ q).base) hopen hcov
  refine ⟨∐ (fun i : s => Y'.affineCover.X i.1), Sigma.desc (fun i : s => Y'.affineCover.f i.1),
    Sigma.desc (fun i : s => Y'.affineCover.f i.1 ≫ q), inferInstance, ?_, ?_, ?_⟩
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (sigmaOpenCover _)]
    intro i
    simpa using! (inferInstance : Flat (Y'.affineCover.f i.1 ≫ q))
  · refine ⟨fun y => ?_⟩
    obtain ⟨i, hi, x, hx⟩ := by simpa using! hs (Set.mem_univ y)
    refine ⟨Sigma.ι (fun i : s => Y'.affineCover.X i.1) ⟨i, hi⟩ x, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]
    exact hx
  · ext1
    simp

/-- **Descent of morphisms along an fppf cover, over an affine base.**

The hypothesis on `g` is the functor-of-points form of the cocycle condition: `g` takes
equal values on any two `T`-points of `Y'` with the same image in `Y`. -/
theorem exists_descent_of_fppf_of_isAffine {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y) [IsAffine Y]
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] (g : Y' ⟶ Z)
    (hg : ∀ {T : Scheme.{u}} (p₁ p₂ : T ⟶ Y'), p₁ ≫ q = p₂ ≫ q → p₁ ≫ g = p₂ ≫ g) :
    ∃ f : Y ⟶ Z, q ≫ f = g := by
  obtain ⟨W, v, p, hW, hpf, hps, hvq⟩ := exists_affine_refinement_of_fppf q
  haveI := hW; haveI := hpf; haveI := hps
  haveI : IsAffineHom p := isAffineHom_of_isAffine p
  obtain ⟨f, hf, -⟩ :=
    descendsMorphismsAlong_of_isAffineHom_of_general_target p (Z := Z) (v ≫ g) (by
      rw [← Category.assoc, ← Category.assoc]
      refine hg _ _ ?_
      rw [Category.assoc, Category.assoc, hvq, pullback.condition])
  refine ⟨f, ?_⟩
  haveI : Flat (pullback.fst q p) := MorphismProperty.pullback_fst _ _ hpf
  haveI : Surjective (pullback.fst q p) := MorphismProperty.pullback_fst _ _ hps
  refine eq_of_comp_eq (pullback.fst q p) ?_
  rw [← Category.assoc, pullback.condition, Category.assoc, hf, ← Category.assoc]
  exact (hg (pullback.fst q p) (pullback.snd q p ≫ v)
    (by rw [Category.assoc, hvq, pullback.condition])).symm

/-- **Descent of morphisms along an fppf cover** (flat, surjective, locally of finite
presentation), into an arbitrary target scheme, over an arbitrary base.

The hypothesis is the functor-of-points form of the cocycle condition: `g` takes equal
values on any two `T`-points of the cover with the same image in the base.  This is the
form the geometric constructions produce (for a torsor, it is invariance under the
group action). -/
theorem exists_descent_of_fppf {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y) [Flat q] [Surjective q]
    [LocallyOfFinitePresentation q] (g : Y' ⟶ Z)
    (hg : ∀ {T : Scheme.{u}} (p₁ p₂ : T ⟶ Y'), p₁ ≫ q = p₂ ≫ q → p₁ ≫ g = p₂ ≫ g) :
    ∃! f : Y ⟶ Z, q ≫ f = g := by
  classical
  refine existsUnique_of_exists q ?_
  set 𝒰 := Y.affineCover with h𝒰
  -- the base change of `q` to a member of the affine cover of `Y`
  have hloc : ∀ i : 𝒰.I₀, ∃ f : 𝒰.X i ⟶ Z,
      pullback.snd q (𝒰.f i) ≫ f = pullback.fst q (𝒰.f i) ≫ g := by
    intro i
    haveI : Flat (pullback.snd q (𝒰.f i)) := MorphismProperty.pullback_snd _ _ ‹Flat q›
    haveI : Surjective (pullback.snd q (𝒰.f i)) :=
      MorphismProperty.pullback_snd _ _ ‹Surjective q›
    haveI : LocallyOfFinitePresentation (pullback.snd q (𝒰.f i)) :=
      MorphismProperty.pullback_snd _ _ ‹LocallyOfFinitePresentation q›
    refine exists_descent_of_fppf_of_isAffine (pullback.snd q (𝒰.f i))
      (pullback.fst q (𝒰.f i) ≫ g) ?_
    intro T p₁ p₂ h
    rw [← Category.assoc, ← Category.assoc]
    refine hg _ _ ?_
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc, h]
  choose f hf using hloc
  -- the local descents agree on overlaps, because the overlaps are dominated by `Y'`
  have hglue : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i
      = pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j := by
    intro i j
    set t : pullback (𝒰.f i) (𝒰.f j) ⟶ Y := pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i with ht
    haveI : Flat (pullback.snd q t) := MorphismProperty.pullback_snd _ _ ‹Flat q›
    haveI : Surjective (pullback.snd q t) := MorphismProperty.pullback_snd _ _ ‹Surjective q›
    refine eq_of_comp_eq (pullback.snd q t) ?_
    have hcond : pullback.fst q t ≫ q = pullback.snd q t ≫ t := pullback.condition
    -- the two sides both compute `w ≫ g`, where `w` is the tautological point of `Y'`
    have hi : pullback.snd q t ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i
        = pullback.fst q t ≫ g := by
      have hlift : pullback.fst q t ≫ q
          = (pullback.snd q t ≫ pullback.fst (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f i := by
        rw [hcond, ht, Category.assoc]
      set u : pullback q t ⟶ pullback q (𝒰.f i) :=
        pullback.lift (pullback.fst q t) (pullback.snd q t ≫ pullback.fst (𝒰.f i) (𝒰.f j))
          hlift with hu
      have h1 : u ≫ pullback.snd q (𝒰.f i)
          = pullback.snd q t ≫ pullback.fst (𝒰.f i) (𝒰.f j) := by
        rw [hu, pullback.lift_snd]
      have h2 : u ≫ pullback.fst q (𝒰.f i) = pullback.fst q t := by
        rw [hu, pullback.lift_fst]
      rw [← Category.assoc, ← h1, Category.assoc, hf i, ← Category.assoc, h2]
    have hj : pullback.snd q t ≫ pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j
        = pullback.fst q t ≫ g := by
      have hlift : pullback.fst q t ≫ q
          = (pullback.snd q t ≫ pullback.snd (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f j := by
        rw [hcond, ht, Category.assoc, pullback.condition]
      set u : pullback q t ⟶ pullback q (𝒰.f j) :=
        pullback.lift (pullback.fst q t) (pullback.snd q t ≫ pullback.snd (𝒰.f i) (𝒰.f j))
          hlift with hu
      have h1 : u ≫ pullback.snd q (𝒰.f j)
          = pullback.snd q t ≫ pullback.snd (𝒰.f i) (𝒰.f j) := by
        rw [hu, pullback.lift_snd]
      have h2 : u ≫ pullback.fst q (𝒰.f j) = pullback.fst q t := by
        rw [hu, pullback.lift_fst]
      rw [← Category.assoc, ← h1, Category.assoc, hf j, ← Category.assoc, h2]
    rw [hi, hj]
  refine ⟨𝒰.glueMorphisms f hglue, ?_⟩
  -- the glued morphism is a descent of `g`, checked on the pullback cover of `Y'`
  refine AlgebraicGeometry.Scheme.Cover.hom_ext
    (CategoryTheory.Precoverage.ZeroHypercover.pullback₁ q 𝒰) _ _ (fun i => ?_)
  show pullback.fst q (𝒰.f i) ≫ q ≫ 𝒰.glueMorphisms f hglue = pullback.fst q (𝒰.f i) ≫ g
  rw [← Category.assoc, pullback.condition, Category.assoc, 𝒰.ι_glueMorphisms f hglue i, hf i]

end VasiuICM.FpqcDescent
