import RequestProject.Crystalline.FlatFppfLocalOnSource

/-!
# Local finite presentation is fppf local on the source (Stacks 02VM): the geometry, proved

Informal source references.

* Stacks project, Tag 02VM: *the property "locally of finite presentation" is fppf
  local on the source*.
* Stacks project, Tag 02VL: the companion statement for flatness, proved in round
  6K in `RequestProject/Crystalline/FlatFppfLocalOnSource.lean`.
* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I; W. Messing, LNM 264, Ch. I: the contracted-product
  construction of the pushout of a vector extension, which is where the descent
  fact is consumed in this project.

## What this file does (round M-CRYS 6N)

The statement carried by rounds 6E–6M as an unproved named hypothesis is

```text
LocallyOfFinitePresentationIsFppfLocalOnSource :
  ∀ (c : P ⟶ Q) (g : Q ⟶ T), Flat c → Surjective c → LocallyOfFinitePresentation c →
    LocallyOfFinitePresentation (c ≫ g) → LocallyOfFinitePresentation g
```

This file proves **all of its scheme-theoretic content**, reducing it to a single
statement of commutative algebra which mentions no schemes at all:

```text
FinitePresentationFaithfullyFlatTowerDescent :
  ∀ (u : A →+* B) (v : B →+* C), v.FaithfullyFlat → v.FinitePresentation →
    (v.comp u).FinitePresentation → u.FinitePresentation
```

(the classical descent of finite presentation along a faithfully flat, finitely
presented *tower* extension — Stacks 00QP-type; see the note on the pinned library
below).  The geometric theorem is

```text
AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent
```

and the project hypothesis is discharged from the algebra statement alone by
`Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent`.

### The proof, and why it is *not* stalkwise

Local finite presentation is **not** a stalk-local condition (finite presentation of
all stalk maps does not imply local finite presentation), so — unlike Stacks 02VL,
which round 6K proved stalkwise — 02VM has to be proved on affine charts.  The
argument implemented here is the classical one:

* fix `x : Q` and a point `p : P` above it (`Surjective c`);
* choose affine opens `W ∋ g x` in `T`, `V₀ ∋ x` in `Q` with `V₀ ≤ g ⁻¹ᵁ W`, and
  `U ∋ p` in `P` with `U ≤ c ⁻¹ᵁ V₀`;
* `c` is flat and locally of finite presentation, hence an open map
  (`AlgebraicGeometry.UniversallyOpen.of_flat`), so `c '' U` is an open neighbourhood
  of `x`; shrink `V₀` to a basic open `V = Q.basicOpen r ⊆ c '' U` containing `x`,
  and shrink `U` to the corresponding basic open `U' = P.basicOpen (c.appLE V₀ U _ r)`,
  which is exactly `U ⊓ c ⁻¹ᵁ V` and is again affine;
* then `Γ(Q, V) → Γ(P, U')` is flat with surjective spectrum map, i.e. *faithfully*
  flat (`AlgebraicGeometry.Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine`
  transported along `AlgebraicGeometry.arrowResLEAppIso`), and of finite
  presentation, while `Γ(T, W) → Γ(P, U')` is of finite presentation;
* the algebra statement applied to the tower `Γ(T, W) → Γ(Q, V) → Γ(P, U')` gives
  finite presentation of `g.appLE W V`, and
  `AlgebraicGeometry.HasRingHomProperty.iff_exists_appLE` assembles these charts into
  `LocallyOfFinitePresentation g`.

### Honest status of the residual algebra input

The pinned Mathlib proves descent of finite presentation along a faithfully flat
**base change** (`Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`,
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`), which is a different
configuration: there the faithfully flat algebra is an algebra over the *bottom*
ring, here it is an algebra over the *middle* ring.  The tower form is a theorem of
EGA IV/Stacks whose classical proof runs through Noetherian approximation and the
spreading out of flatness, neither of which exists in the pinned library.  It is
therefore carried here as an explicit named hypothesis of pure commutative algebra —
never as an axiom — and `LFP_FPPF_LOCAL_ON_SOURCE_AUDIT.md` records the audit.

## Main declarations

* `Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent` — the residual
  commutative-algebra statement (no schemes, no vector groups).
* `Va3.Dieudonne.Messing.finitePresentation_of_bijective_tower` — a proved special
  case, recording that the statement is not vacuous.
* `AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`
  — the geometric theorem: Stacks 02VM from the algebra statement.
* `Va3.Dieudonne.Messing.locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent`
  — the project hypothesis, discharged from the algebra statement.
* `Va3.Dieudonne.Messing.ContractedProductQuotient.Inputs.of_towerDescent` — the
  general (non-split) contracted-product packaging, no longer asking its caller for
  either fppf-local-on-source statement: Stacks 02VL is the theorem of round 6K and
  Stacks 02VM is replaced by the algebra statement above.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM RingHom TopologicalSpace

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

/-! ## 1. The residual statement of commutative algebra -/

/-- **Descent of finite presentation along a faithfully flat tower extension.**

If `v : B → C` is faithfully flat and of finite presentation and the composite
`A → B → C` is of finite presentation, then `u : A → B` is of finite presentation.

This is the algebraic content of Stacks 02VM (the local finite presentation analogue
of `Module.Flat.of_faithfullyFlat_scalarTower`, which round 6K proved and which is the
algebraic content of Stacks 02VL).  It mentions no schemes, no vector groups and no
extensions, and it cannot be specialised to any statement about them. -/
def FinitePresentationFaithfullyFlatTowerDescent : Prop :=
  ∀ {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (u : A →+* B) (v : B →+* C),
    v.FaithfullyFlat → v.FinitePresentation → (v.comp u).FinitePresentation →
      u.FinitePresentation

/-- A proved special case of `FinitePresentationFaithfullyFlatTowerDescent`: the
statement holds whenever the faithfully flat extension `v` happens to be bijective.
(Recorded so that the hypothesis is visibly not vacuous.) -/
theorem finitePresentation_of_bijective_tower {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (u : A →+* B) (v : B →+* C) (hv : Function.Bijective v)
    (huv : (v.comp u).FinitePresentation) : u.FinitePresentation := by
  have h := finitePresentation_respectsIso.left (v.comp u) (RingEquiv.ofBijective v hv).symm huv
  have heq : ((RingEquiv.ofBijective v hv).symm.toRingHom.comp (v.comp u)) = u := by
    ext a
    exact (RingEquiv.ofBijective v hv).symm_apply_apply (u a)
  rwa [heq] at h

/-! ## 2. The scheme-theoretic statement (Stacks 02VM) -/

end Messing
end Dieudonne
end Va3

namespace AlgebraicGeometry
namespace LocallyOfFinitePresentation

/-- **Local finite presentation is fppf local on the source** (Stacks 02VM), from the
descent of finite presentation along faithfully flat tower extensions.

If `c : P ⟶ Q` is flat, surjective and locally of finite presentation and `c ≫ g` is
locally of finite presentation, then so is `g : Q ⟶ T`.

The whole scheme-theoretic content of Stacks 02VM is proved here; the only input is
the statement of commutative algebra
`Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent`. -/
theorem of_comp_of_surjective_of_towerDescent
    (h : Va3.Dieudonne.Messing.FinitePresentationFaithfullyFlatTowerDescent.{u})
    {P Q T : Scheme.{u}} (c : P ⟶ Q) (g : Q ⟶ T) [Flat c] [Surjective c]
    [LocallyOfFinitePresentation c] [LocallyOfFinitePresentation (c ≫ g)] :
    LocallyOfFinitePresentation g := by
  haveI := UniversallyOpen.of_flat c
  have hSU :=
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finitePresentation_holdsForLocalizationAway).left
  rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation) hSU]
  intro x
  obtain ⟨p, rfl⟩ := c.surjective x
  -- affine charts around `g (c p)`, `c p` and `p`
  obtain ⟨W, hW, hgW, -⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
      (Opens.mem_top (g (c p)))
  obtain ⟨V₀, hV₀, hxV₀, hV₀W⟩ := Opens.isBasis_iff_nbhd.mp Q.isBasis_affineOpens
      (show c p ∈ g ⁻¹ᵁ W from hgW)
  obtain ⟨U, hU, hpU, hUV₀⟩ := Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
      (show p ∈ c ⁻¹ᵁ V₀ from hxV₀)
  have hUaff : IsAffineOpen U := hU
  have hV₀aff : IsAffineOpen V₀ := hV₀
  have hWaff : IsAffineOpen W := hW
  -- shrink to a basic open contained in the (open) image of `U`
  let O : Q.Opens := ⟨c.base '' U.1, c.isOpenMap _ U.2⟩
  obtain ⟨r, hrO, hrx⟩ := hV₀aff.exists_basicOpen_le (V := O) ⟨c p, ⟨p, hpU, rfl⟩⟩ hxV₀
  set V : Q.Opens := Q.basicOpen r with hVdef
  set s : Γ(P, U) := (c.appLE V₀ U hUV₀).hom r with hsdef
  set U' : P.Opens := P.basicOpen s with hU'def
  have hVaff : IsAffineOpen V := hV₀aff.basicOpen r
  have hU'aff : IsAffineOpen U' := hUaff.basicOpen s
  have key : U' = U ⊓ c ⁻¹ᵁ V := by
    simp [hU'def, hsdef, hVdef, Scheme.Hom.appLE, Scheme.preimage_basicOpen, Scheme.basicOpen_res]
  have e : V ≤ g ⁻¹ᵁ W := (Q.basicOpen_le r).trans hV₀W
  have e' : U' ≤ c ⁻¹ᵁ V := key ▸ inf_le_right
  have e'' : U' ≤ (c ≫ g) ⁻¹ᵁ W := fun z hz => e (e' hz)
  -- `Γ(Q, V) → Γ(P, U')` is faithfully flat
  have hsurj : Surjective (c.resLE V U' e') := by
    constructor
    rintro ⟨y, hy⟩
    obtain ⟨v, hvU, hcv⟩ := hrO hy
    refine ⟨⟨v, ?_⟩, ?_⟩
    · rw [key]
      exact ⟨hvU, by simpa [hcv] using! hy⟩
    · exact Subtype.ext (by simpa using! hcv)
  have hff : (c.appLE V U' e').hom.FaithfullyFlat := by
    haveI : IsAffine U'.toScheme := hU'aff
    haveI : IsAffine V.toScheme := hVaff
    have h1 := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine
        (f := c.resLE V U' e')).mp ⟨inferInstance, hsurj⟩
    haveI : (RingHom.toMorphismProperty @RingHom.FaithfullyFlat).RespectsIso :=
      RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.FaithfullyFlat.respectsIso
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty @RingHom.FaithfullyFlat)
      (arrowResLEAppIso c V U' e')).mp h1
  -- the two finite-presentation inputs, on the same charts
  have hfpc : (c.appLE V U' e').hom.FinitePresentation :=
    HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) c ‹_› ⟨V, hVaff⟩ ⟨U', hU'aff⟩ e'
  have hfpcg : ((c ≫ g).appLE W U' e'').hom.FinitePresentation :=
    HasRingHomProperty.appLE (P := @LocallyOfFinitePresentation) (c ≫ g) ‹_› ⟨W, hWaff⟩
      ⟨U', hU'aff⟩ e''
  have hcomp : (g.appLE W V e) ≫ (c.appLE V U' e') = (c ≫ g).appLE W U' e'' :=
    Scheme.Hom.appLE_comp_appLE c g W V U' e e'
  refine ⟨⟨W, hWaff⟩, ⟨V, hVaff⟩, hrx, e, ?_⟩
  refine h (g.appLE W V e).hom (c.appLE V U' e').hom hff hfpc ?_
  have hrfl : ((g.appLE W V e) ≫ (c.appLE V U' e')).hom
      = (c.appLE V U' e').hom.comp (g.appLE W V e).hom := rfl
  rw [← hrfl, hcomp]
  exact hfpcg

end LocallyOfFinitePresentation
end AlgebraicGeometry

namespace Va3
namespace Dieudonne
namespace Messing

/-! ## 3. The project hypothesis, reduced to commutative algebra -/

/-- **Stacks 02VM from commutative algebra alone.**  The hypothesis
`LocallyOfFinitePresentationIsFppfLocalOnSource` carried by rounds 6E–6M follows from
the descent of finite presentation along faithfully flat tower extensions; all of its
scheme-theoretic content is proved in
`AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`. -/
theorem locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent
    (h : FinitePresentationFaithfullyFlatTowerDescent.{u}) :
    LocallyOfFinitePresentationIsFppfLocalOnSource.{u} := by
  intro P Q T c g hc hcs hclfp hcglfp
  haveI := hc
  haveI := hcs
  haveI := hclfp
  haveI := hcglfp
  exact LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent h c g

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
  {X : VectorExtensionByGroup A K} {φ : LocallyFreeVectorGroupHom K V}

/-- **The general (non-split) auxiliary fppf inputs, with both fppf-local-on-source
descent facts removed from the caller's obligations.**

For an arbitrary contracted-product quotient `D` the two properties of the descended
projection required by `ContractedProductQuotient.Inputs` follow from local finite
presentation of the quotient morphism, flatness and local finite presentation of
`V → S`, and

* Stacks 02VL, which is the theorem `flatIsFppfLocalOnSource` of round 6K, and
* Stacks 02VM, whose scheme-theoretic content is the theorem
  `AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_of_surjective_of_towerDescent`
  of the present round and whose only remaining input is the statement of commutative
  algebra `FinitePresentationFaithfullyFlatTowerDescent`. -/
theorem ContractedProductQuotient.Inputs.of_towerDescent
    (D : ContractedProductQuotient X φ) (hq : LocallyOfFinitePresentation D.q.left)
    (hVflat : Flat V.toGroup.hom) (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (h : FinitePresentationFaithfullyFlatTowerDescent.{u}) : D.Inputs :=
  .of_fppfLocalOnSource D hq hVflat hVlfp flatIsFppfLocalOnSource
    (locallyOfFinitePresentationIsFppfLocalOnSource_of_towerDescent h)

end Messing
end Dieudonne
end Va3

end
