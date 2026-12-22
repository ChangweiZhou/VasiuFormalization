import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Polynomial.Eval.Defs
import RequestProject.Verified.FaithfullyFlatAmitsur

/-!
# Faithfully flat descent of morphisms of schemes

This file proves — with no external hypotheses — faithfully flat descent of *morphisms into a
fixed scheme* in the affine case, and isolates the single remaining local-to-global statement
for a general target, which is then proved in
`RequestProject/Verified/FpqcMorphismDescentGeneral.lean`.

The predicate is

`DescendsMorphismsAlong q Z` : for every `g : Y' ⟶ Z` whose two pullbacks to `Y' ×_Y Y'`
agree there is a *unique* `f : Y ⟶ Z` with `q ≫ f = g`.

This is the sheaf condition for the representable functor `Hom(-, Z)` with respect to the
one-element cover `q : Y' ⟶ Y`.

## Main results

* `descendsMorphismsAlong_specMap` — **the affine theorem, completely proved**: morphisms into
  an affine scheme `Spec A` descend along `Spec S ⟶ Spec R` for any faithfully flat
  `R`-algebra `S`.  It is deduced from the Amitsur equalizer
  (`VasiuICM.FaithfullyFlatAmitsur.existsUnique_ringHom_lift`).
* `descendsMorphismsAlong_of_isAffine` — the same statement for arbitrary *affine* schemes
  `Y`, `Y'`, `Z` and an arbitrary flat surjective `q : Y' ⟶ Y`.
* `existsUnique_of_exists` — **the uniqueness half in complete generality** (no affineness, no
  separatedness): a flat surjective morphism of schemes is an epimorphism, by Mathlib's
  `AlgebraicGeometry.epi_of_flat_of_surjective` (Stacks 02VW).  In particular *no*
  separatedness hypothesis on the target is used anywhere in this file.
* `descendsMorphismsAlong_of_isAffineHom` — **affine target, arbitrary base, fully proved**:
  morphisms into an affine scheme descend along any affine flat surjective `q : Y' ⟶ Y`, for
  arbitrary schemes `Y`, `Y'`.
  The remaining passage from an affine target to an arbitrary one is carried out in
  `RequestProject/Verified/FpqcMorphismDescentGeneral.lean`
  (`descendsMorphismsAlong_of_isAffineHom_of_general_target`), so nothing about descent of
  morphisms is left as an assumption.
* `not_descendsMorphismsAlong_of_isEmpty_source` — the negative test: without surjectivity the
  descent statement fails, already for the flat (but not faithfully flat) cover
  `Spec 0 ⟶ Spec ℤ`.
-/

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace VasiuICM.FpqcDescent

universe u

/-- **The fpqc sheaf condition for the representable functor `Hom(-, Z)` along a single
morphism `q : Y' ⟶ Y`**: every `g : Y' ⟶ Z` whose two pullbacks to `Y' ×_Y Y'` agree comes
from a unique `f : Y ⟶ Z`. -/
def DescendsMorphismsAlong {Y' Y : Scheme.{u}} (q : Y' ⟶ Y) (Z : Scheme.{u}) : Prop :=
  ∀ g : Y' ⟶ Z, pullback.fst q q ≫ g = pullback.snd q q ≫ g → ∃! f : Y ⟶ Z, q ≫ f = g

/-- **Actual uniqueness, in complete generality.**  For a flat surjective `q` — no affineness
and, in particular, no separatedness of the target — a morphism out of `Y` is determined by
its restriction along `q`, because such a `q` is an epimorphism of schemes
(Stacks 02VW, `AlgebraicGeometry.epi_of_flat_of_surjective`). -/
theorem eq_of_comp_eq {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y) [Flat q] [Surjective q]
    {f₁ f₂ : Y ⟶ Z} (h : q ≫ f₁ = q ≫ f₂) : f₁ = f₂ := by
  haveI : Epi q := Flat.epi_of_flat_of_surjective q
  exact (cancel_epi q).mp h

/-- With `q` flat and surjective, existence of a descent already implies unique existence. -/
theorem existsUnique_of_exists {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y) [Flat q] [Surjective q]
    {g : Y' ⟶ Z} (h : ∃ f : Y ⟶ Z, q ≫ f = g) : ∃! f : Y ⟶ Z, q ≫ f = g := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, fun f' hf' => eq_of_comp_eq q (hf'.trans hf.symm)⟩

/-! ## The affine theorem -/

/-- **Faithfully flat descent of morphisms into an affine scheme, affine cover.**

If `S` is a faithfully flat `R`-algebra and `A` is any ring, then every morphism
`g : Spec S ⟶ Spec A` whose two pullbacks to `Spec S ×_{Spec R} Spec S` agree descends
uniquely along `Spec S ⟶ Spec R`.

This is completely proved: the cocycle condition is translated through
`AlgebraicGeometry.pullbackSpecIso` into the Amitsur equalizer condition
`α a ⊗ₜ 1 = 1 ⊗ₜ α a` on the corresponding ring map `α : A →+* S`, and the descent of `α`
is `VasiuICM.FaithfullyFlatAmitsur.existsUnique_ringHom_lift`. -/
theorem descendsMorphismsAlong_specMap (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Module.FaithfullyFlat R S] :
    DescendsMorphismsAlong (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec (CommRingCat.of A)) := by
  intro g hg
  obtain ⟨ψ, rfl⟩ : ∃ ψ : CommRingCat.of A ⟶ CommRingCat.of S, Spec.map ψ = g := by
    obtain ⟨φ, hφ⟩ := Scheme.Spec.map_surjective (X := Opposite.op (CommRingCat.of S))
      (Y := Opposite.op (CommRingCat.of A)) g
    exact ⟨φ.unop, hφ⟩
  -- transport the cocycle condition through `pullbackSpecIso`
  have h1 : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := S) (B := S))) ≫ Spec.map ψ =
      Spec.map (CommRingCat.ofHom (R := S) (S := S ⊗[R] S)
        (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)))) ≫
        Spec.map ψ := by
    rw [← pullbackSpecIso_inv_fst R S S, ← pullbackSpecIso_inv_snd R S S]
    simp only [Category.assoc]
    rw [hg]
  have h2 : ψ ≫ CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := S) (B := S)) =
      ψ ≫ CommRingCat.ofHom (R := S) (S := S ⊗[R] S)
        (RingHomClass.toRingHom
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S))) :=
    Spec.map_injective (by simpa only [Spec.map_comp] using! h1)
  have hcocycle : ∀ a : A, (ψ.hom a) ⊗ₜ[R] (1 : S) = 1 ⊗ₜ[R] (ψ.hom a) := by
    intro a
    have := congrArg (fun (u : CommRingCat.of A ⟶ CommRingCat.of (S ⊗[R] S)) => u.hom a) h2
    simpa using! this
  obtain ⟨β, hβ, hβuniq⟩ :=
    VasiuICM.FaithfullyFlatAmitsur.existsUnique_ringHom_lift (R := R) (S := S) ψ.hom hcocycle
  refine ⟨Spec.map (CommRingCat.ofHom β), ?_, ?_⟩
  · show Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ Spec.map (CommRingCat.ofHom β) =
      Spec.map ψ
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    simpa using! hβ
  · intro f' hf'
    obtain ⟨χ, rfl⟩ : ∃ χ : CommRingCat.of A ⟶ CommRingCat.of R, Spec.map χ = f' := by
      obtain ⟨φ, hφ⟩ := Scheme.Spec.map_surjective (X := Opposite.op (CommRingCat.of R))
        (Y := Opposite.op (CommRingCat.of A)) f'
      exact ⟨φ.unop, hφ⟩
    have hχ : χ ≫ CommRingCat.ofHom (algebraMap R S) = ψ :=
      Spec.map_injective (by simpa only [Spec.map_comp] using! hf')
    congr 1
    apply CommRingCat.hom_ext
    refine hβuniq χ.hom ?_
    rw [← hχ]
    rfl

/-! ## Transport along isomorphisms, and the abstract affine theorem -/

/-- The descent property only depends on the isomorphism class of the arrow `q` and of the
target `Z`. -/
theorem DescendsMorphismsAlong.transport {Y Y' W W' Z Z' : Scheme.{u}} {q : Y' ⟶ Y} {p : W' ⟶ W}
    (eY : Y ≅ W) (eY' : Y' ≅ W') (hsq : q ≫ eY.hom = eY'.hom ≫ p) (eZ : Z ≅ Z')
    (h : DescendsMorphismsAlong q Z) : DescendsMorphismsAlong p Z' := by
  intro g hg
  have hp : p ≫ eY.inv = eY'.inv ≫ q := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  set g₀ : Y' ⟶ Z := eY'.hom ≫ g ≫ eZ.inv with hg₀
  set m : pullback q q ⟶ pullback p p :=
    pullback.map q q p p eY'.hom eY'.hom eY.hom hsq hsq with hm
  have hmfst : m ≫ pullback.fst p p = pullback.fst q q ≫ eY'.hom := by
    simp [hm]
  have hmsnd : m ≫ pullback.snd p p = pullback.snd q q ≫ eY'.hom := by
    simp [hm]
  have hcoc : pullback.fst q q ≫ g₀ = pullback.snd q q ≫ g₀ := by
    have e1 : pullback.fst q q ≫ g₀ = m ≫ (pullback.fst p p ≫ g) ≫ eZ.inv := by
      rw [hg₀, ← Category.assoc, ← hmfst]; simp
    have e2 : pullback.snd q q ≫ g₀ = m ≫ (pullback.snd p p ≫ g) ≫ eZ.inv := by
      rw [hg₀, ← Category.assoc, ← hmsnd]; simp
    rw [e1, e2, hg]
  obtain ⟨f₀, hf₀, hf₀uniq⟩ := h g₀ hcoc
  have hex : p ≫ (eY.inv ≫ f₀ ≫ eZ.hom) = g := by
    rw [← Category.assoc, hp, Category.assoc, reassoc_of% hf₀, hg₀]
    simp
  have huniq : ∀ f' : W ⟶ Z', p ≫ f' = g → f' = eY.inv ≫ f₀ ≫ eZ.hom := by
    intro f' hf'
    have hqf : q ≫ (eY.hom ≫ f' ≫ eZ.inv) = g₀ := by
      rw [← Category.assoc, hsq, hg₀]
      simp [reassoc_of% hf']
    have hfe := hf₀uniq _ hqf
    rw [← hfe]
    simp
  exact ⟨_, hex, huniq⟩

/-- **Faithfully flat descent of morphisms into an affine scheme, abstract affine form.**

For affine schemes `Y'`, `Y`, `Z` and a flat surjective morphism `q : Y' ⟶ Y`, morphisms into
`Z` descend along `q`.  No separatedness assumption is used. -/
theorem descendsMorphismsAlong_of_isAffine {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [IsAffine Y] [IsAffine Y'] [IsAffine Z] [Flat q] [Surjective q] :
    DescendsMorphismsAlong q Z := by
  have hff : q.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine q).mp ⟨‹_›, ‹_›⟩
  letI : Algebra (Γ(Y, ⊤) : CommRingCat) (Γ(Y', ⊤) : CommRingCat) := q.appTop.hom.toAlgebra
  haveI : Module.FaithfullyFlat (Γ(Y, ⊤) : CommRingCat) (Γ(Y', ⊤) : CommRingCat) := hff
  have hbase := descendsMorphismsAlong_specMap (Γ(Y, ⊤) : CommRingCat) (Γ(Y', ⊤) : CommRingCat)
    (Γ(Z, ⊤) : CommRingCat)
  have hq : Spec.map (CommRingCat.ofHom
      (algebraMap (Γ(Y, ⊤) : CommRingCat) (Γ(Y', ⊤) : CommRingCat))) = Spec.map q.appTop := rfl
  rw [hq] at hbase
  refine DescendsMorphismsAlong.transport (q := Spec.map q.appTop) (p := q)
    Y.isoSpec.symm Y'.isoSpec.symm ?_ Z.isoSpec.symm hbase
  exact Scheme.isoSpec_inv_naturality q

/-! ## Arbitrary base, affine target -/

/-- **Faithfully flat descent of morphisms into an affine scheme, arbitrary base.**

For an affine, flat, surjective morphism `q : Y' ⟶ Y` of schemes — `Y` and `Y'` completely
arbitrary — and an **affine** target `Z`, morphisms into `Z` descend along `q`.

The proof glues the affine theorem `descendsMorphismsAlong_of_isAffine` over an affine open
cover of `Y`: the base change of `q` to an affine open `U ⊆ Y` is a flat surjective morphism
of affine schemes, the descended morphisms agree on overlaps because the base change of `q`
to an overlap is an epimorphism, and Mathlib's `Scheme.Cover.glueMorphisms` assembles them.
No separatedness assumption is used. -/
theorem descendsMorphismsAlong_of_isAffineHom {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [IsAffineHom q] [Flat q] [Surjective q] [IsAffine Z] :
    DescendsMorphismsAlong q Z := by
  intro g hg
  refine existsUnique_of_exists q ?_
  set 𝒰 := Y.affineCover with h𝒰
  -- descend `g` over each affine open piece of `Y`
  have key : ∀ i, ∃ fi : 𝒰.X i ⟶ Z,
      pullback.snd q (𝒰.f i) ≫ fi = pullback.fst q (𝒰.f i) ≫ g := by
    intro i
    haveI : IsAffineHom (pullback.snd q (𝒰.f i)) := MorphismProperty.pullback_snd _ _ ‹_›
    haveI : Flat (pullback.snd q (𝒰.f i)) := MorphismProperty.pullback_snd _ _ ‹_›
    haveI : Surjective (pullback.snd q (𝒰.f i)) := MorphismProperty.pullback_snd _ _ ‹_›
    haveI : IsAffine (pullback q (𝒰.f i)) := isAffine_of_isAffineHom (pullback.snd q (𝒰.f i))
    have hcond : (pullback.fst (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
          pullback.fst q (𝒰.f i)) ≫ q =
        (pullback.snd (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
          pullback.fst q (𝒰.f i)) ≫ q := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := q) (g := 𝒰.f i),
        ← Category.assoc, ← Category.assoc, pullback.condition]
    set m : pullback (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ⟶ pullback q q :=
      pullback.lift _ _ hcond with hm
    have hmfst : m ≫ pullback.fst q q =
        pullback.fst (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
          pullback.fst q (𝒰.f i) := pullback.lift_fst _ _ _
    have hmsnd : m ≫ pullback.snd q q =
        pullback.snd (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
          pullback.fst q (𝒰.f i) := pullback.lift_snd _ _ _
    have hcoc : pullback.fst (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
        (pullback.fst q (𝒰.f i) ≫ g) =
        pullback.snd (pullback.snd q (𝒰.f i)) (pullback.snd q (𝒰.f i)) ≫
          (pullback.fst q (𝒰.f i) ≫ g) := by
      rw [← Category.assoc, ← hmfst, ← Category.assoc, ← hmsnd, Category.assoc, Category.assoc,
        hg]
    obtain ⟨fi, hfi, -⟩ := descendsMorphismsAlong_of_isAffine (pullback.snd q (𝒰.f i))
      (Z := Z) (pullback.fst q (𝒰.f i) ≫ g) hcoc
    exact ⟨fi, hfi⟩
  choose fi hfi using key
  -- the local descents agree on the overlaps
  have hcompat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ fi i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ fi j := by
    intro i j
    haveI : Flat (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    haveI : Surjective (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)) :=
      MorphismProperty.pullback_snd _ _ ‹_›
    refine eq_of_comp_eq (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i)) ?_
    have hPi : pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫ q =
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.fst (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f i := by
      rw [Category.assoc]; exact pullback.condition
    have hPj : pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫ q =
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.snd (𝒰.f i) (𝒰.f j)) ≫ 𝒰.f j := by
      rw [hPi, Category.assoc, Category.assoc, pullback.condition]
    have hi : pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ fi i =
        pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫ g := by
      have h1 := pullback.lift_fst (f := q) (g := 𝒰.f i)
        (pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.fst (𝒰.f i) (𝒰.f j)) hPi
      have h2 := pullback.lift_snd (f := q) (g := 𝒰.f i)
        (pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.fst (𝒰.f i) (𝒰.f j)) hPi
      rw [← Category.assoc, ← h2, Category.assoc, hfi i, ← Category.assoc, h1]
    have hj : pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ fi j =
        pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫ g := by
      have h1 := pullback.lift_fst (f := q) (g := 𝒰.f j)
        (pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.snd (𝒰.f i) (𝒰.f j)) hPj
      have h2 := pullback.lift_snd (f := q) (g := 𝒰.f j)
        (pullback.fst q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i))
        (pullback.snd q (pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i) ≫
          pullback.snd (𝒰.f i) (𝒰.f j)) hPj
      rw [← Category.assoc, ← h2, Category.assoc, hfi j, ← Category.assoc, h1]
    rw [hi, hj]
  -- glue and check
  refine ⟨𝒰.glueMorphisms fi hcompat, ?_⟩
  refine (Precoverage.ZeroHypercover.pullback₁ q 𝒰).hom_ext (fun i => ?_)
  show pullback.fst q (𝒰.f i) ≫ q ≫ 𝒰.glueMorphisms fi hcompat = pullback.fst q (𝒰.f i) ≫ g
  rw [← Category.assoc, pullback.condition, Category.assoc, 𝒰.ι_glueMorphisms, hfi i]

/-! ## The affine-target existence statement -/

/-- The affine-target existence half, stated on its own. -/
theorem exists_descent_of_isAffine_target {Y' Y Z : Scheme.{u}} (q : Y' ⟶ Y)
    [IsAffineHom q] [Flat q] [Surjective q] [IsAffine Z] (g : Y' ⟶ Z)
    (hg : pullback.fst q q ≫ g = pullback.snd q q ≫ g) : ∃ f : Y ⟶ Z, q ≫ f = g :=
  (descendsMorphismsAlong_of_isAffineHom q g hg).exists

/-! ## Negative test: flatness alone does not suffice -/

section Negative

/-- The flat, non-surjective cover `Spec 0 ⟶ Spec ℤ` used for the negative test.  (`PUnit` is
the zero ring; it is a flat ℤ-algebra, and `Spec` of it is empty.) -/
noncomputable def trivialCover : Spec (CommRingCat.of PUnit.{1}) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ PUnit.{1}))

/-- The cover of the negative test is flat. -/
instance : Flat trivialCover := by
  rw [trivialCover, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (inferInstance : Module.Flat ℤ PUnit.{1})

/-- Evaluation of integer polynomials at `0`, as a morphism `Spec ℤ ⟶ Spec ℤ[X]`. -/
noncomputable def evalZero : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)))

/-- Evaluation of integer polynomials at `1`, as a morphism `Spec ℤ ⟶ Spec ℤ[X]`. -/
noncomputable def evalOne : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ)))

lemma evalZero_ne_evalOne : evalZero ≠ evalOne := by
  intro h
  have h2 : CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℤ)) =
      CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ)) := Spec.map_injective h
  have h3 := congrArg (fun u => u.hom Polynomial.X) h2
  simp at h3

lemma trivialCover_comp_eq : trivialCover ≫ evalZero = trivialCover ≫ evalOne := by
  rw [trivialCover, evalZero, evalOne, ← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- **Negative test.**  Dropping surjectivity (keeping flatness) destroys descent of
morphisms: along the flat cover `Spec 0 ⟶ Spec ℤ` the two evaluation morphisms
`Spec ℤ ⟶ Spec ℤ[X]` become equal, so the descended morphism is not unique and the sheaf
condition `DescendsMorphismsAlong` fails. -/
theorem not_descendsMorphismsAlong_trivialCover :
    ¬ DescendsMorphismsAlong trivialCover (Spec (CommRingCat.of (Polynomial ℤ))) := by
  intro h
  obtain ⟨f, -, huniq⟩ := h (trivialCover ≫ evalZero) (by
    rw [← Category.assoc, ← Category.assoc, pullback.condition])
  exact evalZero_ne_evalOne
    ((huniq evalZero rfl).trans (huniq evalOne trivialCover_comp_eq.symm).symm)

/-- The cover of the negative test is indeed not surjective: were it surjective, being flat it
would be an epimorphism, contradicting `trivialCover_comp_eq` and `evalZero_ne_evalOne`. -/
theorem not_surjective_trivialCover : ¬ Surjective trivialCover := by
  intro h
  exact evalZero_ne_evalOne (eq_of_comp_eq trivialCover trivialCover_comp_eq)

end Negative

end VasiuICM.FpqcDescent

#print axioms VasiuICM.FpqcDescent.descendsMorphismsAlong_specMap
#print axioms VasiuICM.FpqcDescent.descendsMorphismsAlong_of_isAffineHom
#print axioms VasiuICM.FpqcDescent.not_descendsMorphismsAlong_trivialCover
