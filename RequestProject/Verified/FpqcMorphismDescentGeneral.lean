import RequestProject.Verified.FpqcMorphismDescent

/-!
# Faithfully flat descent of morphisms into an arbitrary scheme

This file removes the last restriction of `RequestProject/Verified/FpqcMorphismDescent.lean`:
the target scheme no longer has to be affine.

The route is the classical one.  Let `q : Y' ⟶ Y` be an affine, flat, surjective morphism
(hence quasi-compact, hence an fpqc cover), let `Z` be an arbitrary scheme and let
`g : Y' ⟶ Z` satisfy the cocycle condition on `Y' ×_Y Y'`.

* The cocycle condition implies that `g` is constant on the fibres of `q`
  (`apply_eq_apply_of_cocycle`), using Mathlib's description of the points of a fibre product.
* Hence for an affine open `Z_i ⊆ Z` the open set `g⁻¹(Z_i) ⊆ Y'` is saturated for `q`, and
  its image `U_i ⊆ Y` is open because a flat quasi-compact surjection is a topological
  quotient map (Mathlib's `AlgebraicGeometry.Flat.isQuotientMap_of_surjective`, Stacks 02JY).
* Over `U_i` the target is affine, so the affine-target theorem
  `descendsMorphismsAlong_of_isAffineHom` applies to the base change `q ∣_ U_i`.
* The resulting morphisms `U_i ⟶ Z` agree on overlaps because the base change of `q` to an
  overlap is an epimorphism, and glue by `Scheme.Cover.glueMorphisms`.

Main result: `descendsMorphismsAlong_of_isAffineHom_of_general_target`, together with its
existence-only form `exists_descent_of_general_target`.  This closes the last gap left open in
`FpqcMorphismDescent.lean`: descent of morphisms of schemes along an affine faithfully flat
cover is now proved outright, with no external hypothesis and no separatedness hypothesis on
`Z`.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.FpqcDescent

universe u

/-- **A descent datum is constant on the fibres of the cover.**  If the two pullbacks of
`g : Y' ⟶ Z` to `Y' ×_Y Y'` agree, then `g` takes equal values on any two points of `Y'`
with the same image in `Y`. -/
theorem apply_eq_apply_of_cocycle {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y) (g : Y' ⟶ Z)
    (hg : pullback.fst q q ≫ g = pullback.snd q q ≫ g) {x y : Y'} (h : q x = q y) :
    g x = g y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  have hz := congrArg (fun m : pullback q q ⟶ Z => m.base z) hg
  simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at hz
  rw [hz1, hz2] at hz
  exact hz

/-- **Faithfully flat descent of morphisms into an arbitrary scheme.**

For an affine, flat and surjective morphism `q : Y' ⟶ Y` of schemes and an **arbitrary**
scheme `Z`, morphisms into `Z` descend along `q`: every `g : Y' ⟶ Z` whose two pullbacks to
`Y' ×_Y Y'` agree is `q ≫ f` for a unique `f : Y ⟶ Z`.

No separatedness assumption on `Z` is made. -/
theorem descendsMorphismsAlong_of_isAffineHom_of_general_target {Y' Y Z : Scheme.{u}}
    (q : Y' ⟶ Y) [IsAffineHom q] [Flat q] [Surjective q] :
    DescendsMorphismsAlong q Z := by
  intro g hg
  refine existsUnique_of_exists q ?_
  have hpt : ∀ {x y : Y'}, q x = q y → g x = g y := fun h => apply_eq_apply_of_cocycle q g hg h
  have hquot : Topology.IsQuotientMap q.base := Flat.isQuotientMap_of_surjective q
  set 𝒱 := Z.affineCover with h𝒱
  -- the saturated opens of `Y'` and their images in `Y`
  set V : 𝒱.I₀ → Y'.Opens := fun i => g ⁻¹ᵁ (𝒱.f i).opensRange with hV
  have hsat : ∀ (i : 𝒱.I₀), q.base ⁻¹' (q.base '' (V i : Set Y')) = (V i : Set Y') := by
    intro i
    refine subset_antisymm ?_ (Set.subset_preimage_image _ _)
    rintro x ⟨y, hy, hxy⟩
    have : g x = g y := hpt hxy.symm
    simpa [hV, this] using! hy
  have hopen : ∀ i, IsOpen (q.base '' (V i : Set Y')) := by
    intro i
    rw [← hquot.isOpen_preimage, hsat i]
    exact (V i).isOpen
  set U : 𝒱.I₀ → Y.Opens := fun i => ⟨q.base '' (V i : Set Y'), hopen i⟩ with hU
  have hpre : ∀ i, ((q ⁻¹ᵁ U i : Y'.Opens) : Set Y') = (V i : Set Y') := fun i => hsat i
  -- the base change of `q` to `U i`
  have hflat : ∀ i, Flat (q ∣_ U i) := fun i =>
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q (U i)).flip ‹_›
  have hsurj : ∀ i, Surjective (q ∣_ U i) := fun i =>
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q (U i)).flip ‹_›
  have haff : ∀ i, IsAffineHom (q ∣_ U i) := fun i =>
    MorphismProperty.of_isPullback (isPullback_morphismRestrict q (U i)).flip ‹_›
  -- the local descents
  have key : ∀ i, ∃ fi : (U i : Scheme.{u}) ⟶ Z,
      (q ∣_ U i) ≫ fi = (q ⁻¹ᵁ U i).ι ≫ g := by
    intro i
    haveI := hflat i; haveI := hsurj i; haveI := haff i
    -- `g` restricted to `q⁻¹(U i)` factors through the affine open `Z i`
    have hrange : Set.range ((q ⁻¹ᵁ U i).ι ≫ g).base ⊆ Set.range (𝒱.f i).base := by
      rintro _ ⟨x, rfl⟩
      have hx : ((q ⁻¹ᵁ U i).ι x : Y') ∈ (V i : Set Y') := by
        rw [← hpre i]; exact x.2
      simpa [hV] using! hx
    set gi : (q ⁻¹ᵁ U i : Scheme.{u}) ⟶ 𝒱.X i :=
      IsOpenImmersion.lift (𝒱.f i) ((q ⁻¹ᵁ U i).ι ≫ g) hrange with hgi
    have hgifac : gi ≫ 𝒱.f i = (q ⁻¹ᵁ U i).ι ≫ g := IsOpenImmersion.lift_fac _ _ _
    -- the cocycle condition for `gi`
    have hcond : (pullback.fst (q ∣_ U i) (q ∣_ U i) ≫ (q ⁻¹ᵁ U i).ι) ≫ q =
        (pullback.snd (q ∣_ U i) (q ∣_ U i) ≫ (q ⁻¹ᵁ U i).ι) ≫ q := by
      rw [Category.assoc, Category.assoc, ← morphismRestrict_ι q (U i), ← Category.assoc,
        ← Category.assoc, pullback.condition]
    set m : pullback (q ∣_ U i) (q ∣_ U i) ⟶ pullback q q := pullback.lift _ _ hcond with hm
    have hmfst : m ≫ pullback.fst q q =
        pullback.fst (q ∣_ U i) (q ∣_ U i) ≫ (q ⁻¹ᵁ U i).ι := pullback.lift_fst _ _ _
    have hmsnd : m ≫ pullback.snd q q =
        pullback.snd (q ∣_ U i) (q ∣_ U i) ≫ (q ⁻¹ᵁ U i).ι := pullback.lift_snd _ _ _
    have hcoc : pullback.fst (q ∣_ U i) (q ∣_ U i) ≫ gi =
        pullback.snd (q ∣_ U i) (q ∣_ U i) ≫ gi := by
      rw [← cancel_mono (𝒱.f i), Category.assoc, Category.assoc, hgifac, ← Category.assoc,
        ← hmfst, ← Category.assoc, ← hmsnd, Category.assoc, Category.assoc, hg]
    obtain ⟨fi0, hfi0, -⟩ :=
      descendsMorphismsAlong_of_isAffineHom (q ∣_ U i) (Z := 𝒱.X i) gi hcoc
    exact ⟨fi0 ≫ 𝒱.f i, by rw [← Category.assoc, hfi0, hgifac]⟩
  choose fi hfi using key
  -- the `U i` cover `Y`
  have hcover : TopologicalSpace.IsOpenCover U := by
    refine TopologicalSpace.IsOpenCover.mk (top_unique fun y _ => ?_)
    obtain ⟨y', hy'⟩ := q.surjective y
    obtain ⟨i, z, hz⟩ := 𝒱.exists_eq (g y')
    have hy'V : y' ∈ (V i : Set Y') := by
      simp only [hV]
      exact ⟨z, hz⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hy' ▸ ⟨y', hy'V, rfl⟩⟩
  set 𝒰 := Y.openCoverOfIsOpenCover U hcover with h𝒰
  -- the local descents agree on overlaps
  have hcompat : ∀ i j, pullback.fst (U i).ι (U j).ι ≫ fi i =
      pullback.snd (U i).ι (U j).ι ≫ fi j := by
    intro i j
    haveI : Flat (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    haveI : Surjective (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    refine eq_of_comp_eq (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) ?_
    have hPi : (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.fst (U i).ι (U j).ι) ≫ (U i).ι =
        pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ q := by
      rw [Category.assoc]; exact pullback.condition.symm
    have hPj : (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.snd (U i).ι (U j).ι) ≫ (U j).ι =
        pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ q := by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      exact hPi
    have hi := (isPullback_morphismRestrict q (U i)).lift_fst
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.fst (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPi
    have hi' := (isPullback_morphismRestrict q (U i)).lift_snd
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.fst (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPi
    have hj := (isPullback_morphismRestrict q (U j)).lift_fst
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.snd (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPj
    have hj' := (isPullback_morphismRestrict q (U j)).lift_snd
      (pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
        pullback.snd (U i).ι (U j).ι)
      (pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι)) hPj
    calc pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.fst (U i).ι (U j).ι ≫ fi i
        = pullback.fst q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫ g := by
          rw [← Category.assoc, ← hi, Category.assoc, hfi i, ← Category.assoc, hi']
      _ = pullback.snd q (pullback.fst (U i).ι (U j).ι ≫ (U i).ι) ≫
          pullback.snd (U i).ι (U j).ι ≫ fi j := by
          rw [← Category.assoc, ← hj, Category.assoc, hfi j, ← Category.assoc, hj']
  refine ⟨𝒰.glueMorphisms fi hcompat, ?_⟩
  refine (Precoverage.ZeroHypercover.pullback₁ q 𝒰).hom_ext (fun i => ?_)
  show pullback.fst q (U i).ι ≫ q ≫ 𝒰.glueMorphisms fi hcompat = pullback.fst q (U i).ι ≫ g
  have hcond : pullback.snd q (U i).ι ≫ (U i).ι = pullback.fst q (U i).ι ≫ q :=
    pullback.condition.symm
  have h1 := (isPullback_morphismRestrict q (U i)).lift_fst
    (pullback.snd q (U i).ι) (pullback.fst q (U i).ι) hcond
  have h2 := (isPullback_morphismRestrict q (U i)).lift_snd
    (pullback.snd q (U i).ι) (pullback.fst q (U i).ι) hcond
  have hglue : (U i).ι ≫ 𝒰.glueMorphisms fi hcompat = fi i :=
    𝒰.ι_glueMorphisms fi hcompat i
  rw [← Category.assoc, ← hcond, Category.assoc, hglue, ← h1, Category.assoc,
    hfi i, ← Category.assoc, h2]

/-- **Existence half of fpqc descent of morphisms, general target.**

Every morphism into an arbitrary scheme descends along an affine faithfully flat cover.  This
is the statement that `FpqcMorphismDescent.lean` had to leave open; it is now a theorem. -/
theorem exists_descent_of_general_target {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [IsAffineHom q] [Flat q] [Surjective q] (g : Y' ⟶ Z)
    (hg : pullback.fst q q ≫ g = pullback.snd q q ≫ g) : ∃ f : Y ⟶ Z, q ≫ f = g :=
  (descendsMorphismsAlong_of_isAffineHom_of_general_target q g hg).exists

end VasiuICM.FpqcDescent
