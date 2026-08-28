import RequestProject.Conditional.HodgeCoverTheory
import RequestProject.Concrete.TotallyRealSourceField
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.AffineGroupBaseChange
import RequestProject.Concrete.AdelicLevel
import RequestProject.Concrete.GenericFibreLocalization
import RequestProject.Concrete.SplitTorusBaseChange

/-!
# The corrected source data of the good Hodge cover (Vasiu §6.5.1, Theorem 6.5.1.1)

## The source clauses

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(arXiv `math/0307098`), §6.5.1 and Theorem 6.5.1.1:

> So we can assume that `G` is a simple `ℚ`-group.  We deduce the existence of
> a totally real number field `F` and of an absolutely simple adjoint group
> `G^s` over `F` such that `G = Res_{F/ℚ} G^s`.  […]  As `G` is unramified over
> `ℚ_p`, `F` is unramified over `p` […].
>
> **6.5.1.1 Theorem.**  Let `K` be a quadratic totally imaginary extension of
> `F`, unramified over `p`.  Then there is a Shimura variety `Sh(G₁,X₁)` of
> Hodge type such that:
>
> a) `Sh(G,X)` is its adjoint Shimura variety;
> b) for any Shimura variety `Sh(G̃₁,X̃₁)` of abelian type with
>    `(G̃₁^ad, X̃₁^ad) = (G,X)`, there is an isogeny `G₁^der → G̃₁^der`;
> c) its reflex field is the composite field of `E(G,X)` and
>    `E(Res_{K/ℚ} 𝔾_m, h_T)`;
> d) it has a good embedding in a Siegel modular variety with respect to `p`.

## What this file changes

`RequestProject/Conditional/HodgeCoverTheory.lean` models this clause by a
structure in which the *caller* supplies, as bare types and bare predicates on
bare types, the words

```text
ShimuraDatum, IsHodgeDatum, AdjointGroup, DerivedGroup, IsIsogeny,
IntegralModel, IsIntegralModel, IsUnramified, HyperspecialLevel,
IsLevelCompatible, IsCentralExtension
```

together with abstract `Group`s for `G`, `G₁` and the abelian realizations.
Nothing in that signature refers to an algebraic group, so `IsIsogeny f` did not
imply anything about `f`, and `HyperspecialLevel G p` was an arbitrary type.

This file replaces that vocabulary, wherever the repository can, by actual
mathematical carriers:

| source object | carrier used here |
|---|---|
| the `ℚ`-groups `G`, `G₁`, and the abelian realizations | actual `VasiuICM.AffineGroupHopf ℚ` |
| `G₁ → G^ad = G` | an actual `AffineGroupHopf.Hom`, with actual central kernel |
| the derived groups `G₁^der`, `G̃₁^der` | actual `AffineGroupHopf.ClosedSubgroup`s |
| "there is an isogeny `G₁^der → G̃₁^der`" | an actual morphism which is an actual central isogeny in the shared sense `VasiuICM.AffineGroupHopf.Hom.IsCentralIsogeny` (Job A's carrier) |
| `F` totally real, unramified at `p` | the actual `VasiuICM.TotallyRealUnramifiedField p` |
| `G^s` absolutely simple adjoint over `F` | an actual `AffineGroupHopf F` |
| `G = Res_{F/ℚ} G^s` | the single typed Weil-restriction boundary `IsWeilRestrictionOf`, whose content is the actual adjunction on points |
| the integral model of `G₁` at `p` | an actual `AffineGroupHopf ℤ_(p)` with an actual isomorphism from its base change to `ℚ` |
| the hyperspecial level at `p` | the actual `Subgroup (G₁(ℚ))` of `ℤ_(p)`-integral points |
| level compatibility | an actual containment of actual subgroups |
| `E(G,X)`, `E(cover)`, the compositum | the actual `VasiuICM.ReflexNumberField` and `ReflexNumberField.composite` |
| the good lattice and good embedding at `p` | the already corrected `VasiuICM.GoodLatticeSourceContext`, now indexed by the actual group `G₁(ℚ)` of rational points of the actual represented group |

What remains genuinely external is quarantined in exactly two places:

* `ShimuraDatumBoundary` — the Shimura-datum side (`X`, Deligne's axioms, Hodge
  type, abelian type, the value of `E(G,X)`).  There is *one* such boundary, not
  ten independent predicates;
* `GoodEmbeddingBoundary` — reductivity of the integral Zariski closure
  (Vasiu §5.8.3 (2)) and goodness of an embedding with respect to `p`
  (Vasiu §5.8.1), both indexed by actual contexts;

plus the single Weil-restriction construction boundary `IsWeilRestrictionOf`.

See `HODGE_COVER_ARCHITECTURE_INVERSION_REPORT.md`.
-/

namespace VasiuICM

universe v

open scoped TensorProduct

/-! ## The Weil-restriction boundary (Vasiu §6.5.1, `G = Res_{F/ℚ} G^s`) -/

/-- **`RH` is the Weil restriction `Res_{A/k} H` of the represented `A`-group
`H`.**

This is the *only* Weil-restriction boundary of the development, and it is a
typed statement about actual objects: an actual finite `k`-algebra `A`, an
actual represented affine group `H` over `A`, and an actual represented affine
group `RH` over `k`.  Its content is the defining adjunction on points,

```text
(Res_{A/k} H)(B)  ≃  H(A ⊗_k B)   for every commutative k-algebra B,
```

as an isomorphism of the *actual* point groups.  Nothing here is a caller-chosen
type-valued function: the caller who wants to use a Weil restriction must
exhibit an actual affine group over `k` and an actual family of group
isomorphisms.

Pinned Mathlib has no Weil restriction of affine group schemes, so this datum
cannot yet be constructed in general; it is the honest boundary. -/
noncomputable def weilRestrictionTensorMap
    {k : Type} [CommRing k]
    (A : Type) [CommRing A] [Algebra k A]
    {B C : Type} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) : (A ⊗[k] B) →ₐ[A] (A ⊗[k] C) where
  toRingHom :=
    (Algebra.TensorProduct.map (AlgHom.id A A) f).toRingHom
  commutes' a := by
    simp [Algebra.TensorProduct.algebraMap_apply]

structure IsWeilRestrictionOf {k : Type} [CommRing k] (A : Type) [CommRing A]
    [Algebra k A] [Module.Finite k A] (H : AffineGroupHopf.{0, v} A)
    (RH : AffineGroupHopf.{0, v} k) where
  /-- The defining adjunction of the Weil restriction, on actual point
  groups. -/
  pointsEquiv : ∀ (B : Type) [CommRing B] [Algebra k B],
    RH.Points B ≃* H.Points (A ⊗[k] B)
  /-- The point adjunction is natural in the test `k`-algebra. -/
  pointsEquiv_natural :
    ∀ {B C : Type} [CommRing B] [CommRing C]
      [Algebra k B] [Algebra k C]
      (f : B →ₐ[k] C) (x : RH.Points B),
      pointsEquiv C (AffineGroupHopf.Points.mapAlg RH f x) =
        AffineGroupHopf.Points.mapAlg H (weilRestrictionTensorMap A f)
          (pointsEquiv B x)

namespace IsWeilRestrictionOf

/-- Restriction of scalars along the identity extension is canonically the
original represented affine group.  The defining point adjunction is induced
by the tensor-product left unitor `ℚ ⊗[ℚ] B ≃ₐ[ℚ] B`. -/
noncomputable def identity (H : AffineGroupHopf.{0, v} ℚ) :
    IsWeilRestrictionOf.{v} ℚ H H where
  pointsEquiv := fun B _ _ =>
    { toFun := AffineGroupHopf.Points.mapAlg H
        (Algebra.TensorProduct.lid ℚ B).symm.toAlgHom
      invFun := AffineGroupHopf.Points.mapAlg H
        (Algebra.TensorProduct.lid ℚ B).toAlgHom
      left_inv := by
        intro f
        apply AffineGroupHopf.Points.ext
        intro x
        simp [AffineGroupHopf.Points.mapAlg_apply]
      right_inv := by
        intro f
        apply AffineGroupHopf.Points.ext
        intro x
        simp [AffineGroupHopf.Points.mapAlg_apply]
      map_mul' := by
        intro f g
        exact (AffineGroupHopf.Points.mapAlg H
          (Algebra.TensorProduct.lid ℚ B).symm.toAlgHom).map_mul f g }
  pointsEquiv_natural := by
    intro B C _ _ _ _ f x
    apply AffineGroupHopf.Points.ext
    intro a
    simp [AffineGroupHopf.Points.mapAlg_apply, weilRestrictionTensorMap]

end IsWeilRestrictionOf

/-! ## The single Shimura-datum boundary -/

/-- **The one quarantined Shimura-theoretic boundary.**

Shimura data `X` (a `G(ℝ)`-conjugacy class of morphisms `𝕊 → G_ℝ` satisfying
Deligne's axioms) are not formalized in this repository, and neither is the
Hodge-cocharacter class `[μ_X]` which computes the reflex field.  Instead of
scattering that ignorance over ten caller-chosen predicates on caller-chosen
types, it is concentrated here.

Note what is *not* caller-chosen even so:

* the group side of every predicate is an actual represented affine group over
  `ℚ`, never a bare `Type` with a `Group` instance;
* the reflex-field side is the actual `VasiuICM.ReflexNumberField`, a finite
  subextension of `ℚ` inside the fixed algebraic closure, and its compositum is
  the actual field compositum. -/
structure ShimuraDatumBoundary where
  /-- The set of Shimura data `X` (Vasiu §2.5). -/
  Datum : Type v
  /-- "`(G,X)` is a Shimura pair" — Deligne's axioms for the actual represented
  `ℚ`-group `G`. -/
  IsShimuraPair : AffineGroupHopf.{0, v} ℚ → Datum → Prop
  /-- "`(G,X)` is of adjoint abelian type" (Vasiu §6.4.2). -/
  IsAdjointAbelianType : AffineGroupHopf.{0, v} ℚ → Datum → Prop
  /-- "`(G,X)` is of Hodge type" (Vasiu §2.5). -/
  IsHodgeType : AffineGroupHopf.{0, v} ℚ → Datum → Prop
  /-- "`(G,X)` is of abelian type" (Vasiu §2.5), as in 6.5.1.1 b). -/
  IsAbelianType : AffineGroupHopf.{0, v} ℚ → Datum → Prop
  /-- **Vasiu §2.4:** an actual represented group morphism `f : G₁ → G₂`
  takes the datum `X₁` into `X₂`.  This is the datum-side relation which turns
  a group morphism into a map of Shimura pairs; it is deliberately part of the
  single Shimura-theory boundary rather than an unindexed proposition attached
  later to a desired geometric map. -/
  MapsDatum : {G₁ G₂ : AffineGroupHopf.{0, v} ℚ} →
    AffineGroupHopf.Hom G₁ G₂ → Datum → Datum → Prop
  /-- The adjoint Shimura datum `X^ad` of `X`. -/
  adjointDatum : Datum → Datum
  /-- **Vasiu §2.6**: the reflex field `E(G,X) ⊂ Qbar`.  The codomain is the
  actual `ReflexNumberField`; only the value is external. -/
  reflexField : Datum → ReflexNumberField
  /-- **Vasiu §6.5.1.1(c)**: the reflex field `E(Res_{K/ℚ} 𝔾_m, h_T)` of the
  zero-dimensional toric datum attached to the cover. -/
  toricReflexField : Datum → ReflexNumberField

/-- **A map of Shimura pairs in the exact sense of Va3 §2.4.**  The group
side is an actual morphism of represented affine groups and the datum-side
condition is the fixed relation supplied by `ShimuraDatumBoundary`; no
Shimura-variety or integral-model conclusion is stored here. -/
structure ShimuraPairMap (S : ShimuraDatumBoundary.{v})
    (G₁ G₂ : AffineGroupHopf.{0, v} ℚ) (X₁ X₂ : S.Datum) where
  /-- The actual group homomorphism `G₁ → G₂`. -/
  hom : AffineGroupHopf.Hom G₁ G₂
  /-- The homomorphism takes `X₁` into `X₂`. -/
  mapsDatum : S.MapsDatum hom X₁ X₂

/-! ## The good-lattice / good-embedding boundary (Vasiu §§5.8.1, 5.8.3) -/

/-- **The two external group-scheme conditions of Vasiu §§5.8.1 and 5.8.3.**

Both are indexed by the corrected contexts of
`RequestProject/Concrete/GoodLattice.lean`, which carry the actual symplectic
space `(W,ψ)`, the actual injective map `f`, the actual `ℤ_(p)`-lattice `L` and
the actual prime; neither is a bare proposition, and the perfectness half of
§5.8.3 is *not* here, because it is an actual statement and is proved. -/
structure GoodEmbeddingBoundary where
  /-- **Vasiu §5.8.3 (2)**: the Zariski closure of `G` in `GSp(L,ψ)` is a
  reductive group scheme over `ℤ_(p)`. -/
  IsReductiveZariskiClosureWithRespectTo : {G : Type v} → [Group G] → {p : ℕ} →
    {hp : p.Prime} → GoodLatticeSourceContext p hp G → Prop
  /-- **Vasiu §5.8.1**: `f` is a good embedding in a Siegel modular variety with
  respect to `p`. -/
  IsGoodEmbeddingWithRespectTo : {G : Type v} → [Group G] → {p : ℕ} →
    {hp : p.Prime} → SymplecticEmbeddingContext p hp G → Prop

/-- **Vasiu §5.8.3, Definition** for the corrected carrier: a `ℤ_(p)`-lattice is
good with respect to `f` when `ψ` induces a perfect form on it — an actual
mathematical statement — and the integral Zariski closure is reductive — the one
external half. -/
def GoodEmbeddingBoundary.IsGoodLatticeWithRespectTo (L : GoodEmbeddingBoundary.{v})
    {G : Type v} [Group G] {p : ℕ} {hp : p.Prime}
    (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ctx.InducesPerfectFormOnLattice ∧ L.IsReductiveZariskiClosureWithRespectTo ctx

/-! ## Integral models and hyperspecial levels, on actual carriers -/

/-- **An integral model at `p` of a represented `ℚ`-group**, in the sense used
by Vasiu §6.5.1 b) ("`G` is unramified over `ℚ_p`", witnessed by a reductive
`ℤ_(p)`-model): an actual represented affine group over the actual ring
`ℤ_(p)`, reductive in the sense of the shared external boundary, together with
an actual isomorphism of its base change to `ℚ` with the given `ℚ`-group.

This replaces the former caller-chosen `IntegralModel : Type u → ℕ → Type u`
together with the two predicates `IsIntegralModel` and `IsUnramified`: the model
is an actual group scheme over an actual ring, the comparison with the generic
fibre is an actual isomorphism of represented groups (bijectivity of the
coordinate map), and unramifiedness at `p` is *the existence of this datum*. -/
structure IntegralModelAtP (p : ℕ) (hp : p.Prime)
    (G : AffineGroupHopf.{0, v} ℚ) where
  /-- The actual `ℤ_(p)`-group scheme. -/
  model : AffineGroupHopf.{0, v} (IntLocalizedAt p hp)
  /-- It is reductive over `ℤ_(p)` (the external boundary, on the actual
  model). -/
  modelReductive : AffineGroupHopf.IsReductive model
  /-- The comparison morphism from the actual generic fibre `model ×_{ℤ_(p)} ℚ`
  to `G`. -/
  genericFibreComparison : AffineGroupHopf.Hom (model.baseChange ℚ) G
  /-- The comparison is an actual isomorphism: its coordinate map is
  bijective. -/
  genericFibreComparison_isIso : genericFibreComparison.IsIsomorphism

namespace IntegralModelAtP

variable {p : ℕ} {hp : p.Prime} {G : AffineGroupHopf.{0, v} ℚ}

/-- The integral model is schematically dense in its rational generic fibre.
This is derived from reductivity through flatness, rather than included as an
independent part of the integral-model datum. -/
theorem toGenericFibre_injective (M : IntegralModelAtP p hp G) :
    Function.Injective (M.model.toGenericFibre ℚ) := by
  letI : Module.Flat (IntLocalizedAt p hp) M.model.Coord :=
    M.modelReductive.isFlat
  exact GenericFibreLocalization.incl_injective_of_flat ℚ M.model.Coord

/-- **The integral points `𝒢(ℤ_(p))` of the integral model**, an actual group:
the group of `ℤ_(p)`-points of the actual `ℤ_(p)`-group scheme. -/
noncomputable def integralPoints (M : IntegralModelAtP p hp G) : Type v :=
  M.model.Points (IntLocalizedAt p hp)

noncomputable instance (M : IntegralModelAtP p hp G) : Group M.integralPoints :=
  inferInstanceAs (Group (M.model.Points (IntLocalizedAt p hp)))

/-- **The map `𝒢(ℤ_(p)) → G(ℚ)`**, an actual group homomorphism: extend the
scalars of an integral point along the actual inclusion `ℤ_(p) ↪ ℚ`, use the
actual base-change identification of points, and push forward along the actual
comparison isomorphism. -/
noncomputable def integralPointsToRational (M : IntegralModelAtP p hp G) :
    M.integralPoints →* G.Points ℚ :=
  (AffineGroupHopf.Hom.pointsMap (A := ℚ) M.genericFibreComparison).comp
    (((AffineGroupHopf.pointsBaseChangeEquiv M.model ℚ ℚ).symm : M.model.Points ℚ ≃*
        (M.model.baseChange ℚ).Points ℚ).toMonoidHom.comp
      (AffineGroupHopf.Points.mapAlg M.model
        (Algebra.ofId (IntLocalizedAt p hp) ℚ)))

/-- The rational points integral over `Z_(p)`: the image
`G(Z_(p)) -> G(Q)`. This is a useful arithmetic subgroup, but it is not the
hyperspecial local level `G(Z_p) <= G(Q_p)`. -/
noncomputable def rationalIntegralLevel (M : IntegralModelAtP p hp G) :
    Subgroup (G.Points ℚ) :=
  M.integralPointsToRational.range

/-- Every element of the rational integral level is the image of an actual
`Z_(p)`-point. -/
theorem mem_rationalIntegralLevel_iff
    (M : IntegralModelAtP p hp G) (g : G.Points ℚ) :
    g ∈ M.rationalIntegralLevel ↔
      ∃ x : M.integralPoints, M.integralPointsToRational x = g :=
  Iff.rfl

/-- The comparison isomorphism of an integral model induces an isomorphism of
the actual groups of `ℚ`-points. -/
noncomputable def rationalPointsEquiv (M : IntegralModelAtP p hp G) :
    (M.model.baseChange ℚ).Points ℚ ≃* G.Points ℚ :=
  M.genericFibreComparison_isIso.pointsMulEquiv ℚ

/-- An integral morphism carries the source rational integral level into the
target rational integral level when its generic fibre is the given rational
morphism. -/
theorem map_rationalIntegralLevel_le
    {H : AffineGroupHopf.{0, v} ℚ}
    (MG : IntegralModelAtP p hp G) (MH : IntegralModelAtP p hp H)
    (fZ : AffineGroupHopf.Hom MG.model MH.model)
    (fQ : AffineGroupHopf.Hom G H)
    (compatibility :
      AffineGroupHopf.Hom.comp MH.genericFibreComparison (fZ.baseChange ℚ) =
        AffineGroupHopf.Hom.comp fQ MG.genericFibreComparison) :
    MG.rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ) fQ) ≤
      MH.rationalIntegralLevel := by
  have pointsMap_integralPointsToRational
      (x : MG.integralPoints) :
      MH.integralPointsToRational
          (AffineGroupHopf.Hom.pointsMap (A := IntLocalizedAt p hp) fZ x) =
        AffineGroupHopf.Hom.pointsMap (A := ℚ) fQ
          (MG.integralPointsToRational x) := by
    have hbase :
        (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ).symm
            (AffineGroupHopf.Points.mapAlg MH.model
              (Algebra.ofId (IntLocalizedAt p hp) ℚ)
              (AffineGroupHopf.Hom.pointsMap (A := IntLocalizedAt p hp) fZ x)) =
          AffineGroupHopf.Hom.pointsMap (A := ℚ) (fZ.baseChange ℚ)
            ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ).symm
              (AffineGroupHopf.Points.mapAlg MG.model
                (Algebra.ofId (IntLocalizedAt p hp) ℚ) x)) := by
      apply (AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ).injective
      rw [MulEquiv.apply_symm_apply,
        AffineGroupHopf.pointsBaseChangeEquiv_naturality,
        MulEquiv.apply_symm_apply]
      apply AffineGroupHopf.Points.ext
      intro b
      rfl
    change
      AffineGroupHopf.Hom.pointsMap (A := ℚ) MH.genericFibreComparison
          ((AffineGroupHopf.pointsBaseChangeEquiv MH.model ℚ ℚ).symm
            (AffineGroupHopf.Points.mapAlg MH.model
              (Algebra.ofId (IntLocalizedAt p hp) ℚ)
              (AffineGroupHopf.Hom.pointsMap (A := IntLocalizedAt p hp) fZ x))) =
        AffineGroupHopf.Hom.pointsMap (A := ℚ) fQ
          (AffineGroupHopf.Hom.pointsMap (A := ℚ) MG.genericFibreComparison
            ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ).symm
              (AffineGroupHopf.Points.mapAlg MG.model
                (Algebra.ofId (IntLocalizedAt p hp) ℚ) x)))
    rw [hbase]
    apply AffineGroupHopf.Points.ext
    intro a
    have hcompat := congrArg
      (fun q => AffineGroupHopf.Hom.pointsMap (A := ℚ) q
        ((AffineGroupHopf.pointsBaseChangeEquiv MG.model ℚ ℚ).symm
          (AffineGroupHopf.Points.mapAlg MG.model
            (Algebra.ofId (IntLocalizedAt p hp) ℚ) x))) compatibility
    simpa [AffineGroupHopf.Hom.pointsMap_comp,
      AffineGroupHopf.Hom.pointsMap_apply,
      AffineGroupHopf.Points.mapAlg_apply] using congrArg (fun z => z a) hcompat
  rintro g ⟨x, hx, rfl⟩
  obtain ⟨xZ, rfl⟩ := hx
  refine ⟨AffineGroupHopf.Hom.pointsMap (A := IntLocalizedAt p hp) fZ xZ, ?_⟩
  exact pointsMap_integralPointsToRational xZ

end IntegralModelAtP

/-! ## Abelian-type realizations (Vasiu §6.5.1.1 b)) -/

/-- **An abelian-type realization of the fixed adjoint datum** (the object
quantified over in Vasiu 6.5.1.1 b)): an actual represented `ℚ`-group together
with a datum of abelian type whose adjoint datum is the given one, and the
actual closed subgroup playing the role of its derived group. -/
structure AbelianTypeRealization (S : ShimuraDatumBoundary.{v}) (X : S.Datum) where
  /-- The actual represented `ℚ`-group `G̃₁`. -/
  group : AffineGroupHopf.{0, v} ℚ
  /-- Its Shimura datum `X̃₁`. -/
  datum : S.Datum
  /-- `(G̃₁,X̃₁)` is of abelian type. -/
  isAbelianType : S.IsAbelianType group datum
  /-- Its adjoint datum is the fixed one: `(G̃₁^ad, X̃₁^ad) = (G,X)`. -/
  adjointDatum_eq : S.adjointDatum datum = X
  /-- The derived group `G̃₁^der`, an actual closed subgroup. -/
  derived : group.ClosedSubgroup

/-! ## The corrected source data of Theorem 6.5.1.1 -/

/-- **The corrected good-Hodge-cover source data.**

The fields are partitioned as required by the inversion:

**Constructed / actual.**  The prime; the represented `ℚ`-groups `G` and `G₁`
and every morphism between them; the closed subgroups (centre of the cover, the
derived groups); the totally real field `F` and the represented `F`-group
`G^s`; the reflex fields and the compositum identity of 6.5.1.1 c); the good
lattice context of §5.8.3 with its actual symplectic space, actual lattice and
actual injective map, now indexed by the actual group `G₁(ℚ)` of rational
points; the integral models at `p` and the hyperspecial levels as actual
subgroups of actual point groups, with an actual containment expressing level
compatibility.

**External boundary.**  Only: the Shimura-datum vocabulary `S`; the two
conditions of `GoodEmbeddingBoundary`; the Weil-restriction datum; and the
SGA 3 base-change theorem applied to the actual reductive integral model.
Reductivity and fppf surjectivity are actual predicates
`AffineGroupHopf.IsReductive` and
`AffineGroupHopf.Hom.IsFppfSurjective`; in particular reductivity of the
adjoint rational group is derived rather than caller-selected. -/
structure CorrectedGoodHodgeCoverSourceData (p : ℕ) (hp : p.Prime)
    (S : ShimuraDatumBoundary.{v})
    (L : GoodEmbeddingBoundary.{v}) where
  /-- **Vasiu §6.4.2**: `p ≥ 5`. -/
  five_le_p : 5 ≤ p
  /-- The adjoint `ℚ`-group `G` of the input adjoint abelian-type datum, an
  actual represented affine group. -/
  adjointGroup : AffineGroupHopf.{0, v} ℚ
  /-- **Vasiu §6.5.1**: the totally real number field `F`, unramified at `p`.
  An actual number field with the actual Mathlib properties. -/
  totallyRealField : TotallyRealUnramifiedField.{0} p
  /-- **Vasiu §6.5.1**: the absolutely simple adjoint group `G^s` over `F`, an
  actual represented affine group over the actual field `F`. -/
  simpleAdjointGroupOverF : AffineGroupHopf.{0, v} totallyRealField.carrier
  /-- **Vasiu §6.5.1**: `G = Res_{F/ℚ} G^s`.  The single Weil-restriction
  boundary, indexed by the actual field extension and the two actual
  represented groups. -/
  isWeilRestriction :
    IsWeilRestrictionOf.{v} totallyRealField.carrier simpleAdjointGroupOverF adjointGroup
  /-- The Hodge-type cover group `G₁`, an actual represented affine group. -/
  coverGroup : AffineGroupHopf.{0, v} ℚ
  /-- The cover datum `X₁`. -/
  coverDatum : S.Datum
  /-- `(G,X₁^ad)` is a Shimura pair.  The adjoint datum is the value of the
  fixed semantic construction `S.adjointDatum`; it is not caller-selected. -/
  adjointIsShimuraPair : S.IsShimuraPair adjointGroup (S.adjointDatum coverDatum)
  /-- **Vasiu §6.4.2**: `(G,X₁^ad)` is of adjoint abelian type. -/
  adjointIsAdjointAbelianType :
    S.IsAdjointAbelianType adjointGroup (S.adjointDatum coverDatum)
  /-- `(G₁,X₁)` is a Shimura pair. -/
  coverIsShimuraPair : S.IsShimuraPair coverGroup coverDatum
  /-- **Vasiu §6.5.1.1**: `Sh(G₁,X₁)` is of Hodge type. -/
  coverIsHodgeType : S.IsHodgeType coverGroup coverDatum
  /-- **Vasiu §6.5.1.1 a)**, group side: the actual adjoint morphism
  `G₁ → G`. -/
  coverToAdjoint : AffineGroupHopf.Hom coverGroup adjointGroup
  /-- **Vasiu §2.4, datum side:** the adjoint morphism takes `X₁` into its
  constructed adjoint datum and hence is an actual map of Shimura pairs, not
  merely a group homomorphism. -/
  coverToAdjoint_mapsDatum :
    S.MapsDatum coverToAdjoint coverDatum (S.adjointDatum coverDatum)
  /-- The centre `Z(G₁)`, an actual closed subgroup of the actual cover
  group. -/
  coverCentre : coverGroup.ClosedSubgroup
  /-- The centre is central: the actual functor-of-points condition. -/
  coverCentre_isCentral : coverCentre.IsCentral
  /-- `G = G₁/Z(G₁)`: the actual kernel equality and schematic dominance of the
  shared `AffineGroupHopf.Hom.IsCentralQuotientPresentation`, plus the external
  fppf surjectivity.  No quotient group scheme is faked: `G` is supplied as an
  actual represented group and constrained by actual conditions. -/
  coverToAdjoint_isCentralQuotient : AffineGroupHopf.Hom.IsCentralQuotient coverCentre coverToAdjoint
  /-- The derived group `G₁^der`, an actual closed subgroup. -/
  coverDerived : coverGroup.ClosedSubgroup
  /-- **Vasiu §6.5.1.1 b)**: for *every* abelian-type realization of the same
  adjoint datum there is an isogeny `G₁^der → G̃₁^der`.  Both the map and the
  isogeny property are actual: an actual morphism of actual represented groups
  which is a central isogeny in the shared sense of Job A. -/
  derivedIsogeny : ∀ R : AbelianTypeRealization S (S.adjointDatum coverDatum),
    { φ : AffineGroupHopf.Hom coverDerived.toAffineGroup R.derived.toAffineGroup //
      AffineGroupHopf.Hom.IsCentralIsogeny φ }
  /-- **Vasiu §6.5.1.1 c)**: `E(G₁,X₁) = E(G,X) · E(Res_{K/ℚ} 𝔾_m, h_T)`, an
  actual equality of actual subfields of the fixed algebraic closure of `ℚ`,
  with the actual field compositum. -/
  reflexFieldCompatibility :
    S.reflexField coverDatum =
      ReflexNumberField.composite (S.reflexField (S.adjointDatum coverDatum))
        (S.toricReflexField coverDatum)
  /-- **Vasiu §§5.8.3, 6.5.1.1 d)**: the good-lattice context of the cover,
  indexed by the *actual* group `G₁(ℚ)` of rational points of the actual
  represented cover group. -/
  goodLatticeContext : GoodLatticeSourceContext.{v} p hp (coverGroup.Points ℚ)
  /-- The lattice is good with respect to `f` (perfectness proved, integral
  reductivity external). -/
  goodLatticeAtP : L.IsGoodLatticeWithRespectTo goodLatticeContext
  /-- **Vasiu §6.5.1.1 d)**: the embedding is good with respect to `p`. -/
  goodEmbeddingAtP : L.IsGoodEmbeddingWithRespectTo goodLatticeContext.embedding
  /-- The integral model of the cover at `p`: an actual reductive `ℤ_(p)`-group
  scheme with actual generic fibre `G₁`. -/
  coverIntegralModel : IntegralModelAtP p hp coverGroup
  /-- **Vasiu §6.5.1 b)**: `G` is unramified over `ℚ_p`, witnessed by an actual
  reductive `ℤ_(p)`-model of the actual adjoint group. -/
  adjointIntegralModel : IntegralModelAtP p hp adjointGroup
  /-- **SGA 3, Exposé XIX, Definition 2.7 (base-change stability),** applied
  to the actual carried integral model: its actual rational generic fibre is
  reductive.  This semantically prior source input replaces the former
  caller-supplied reductivity assertion on `adjointGroup`; that assertion is
  now derived through `genericFibreComparison_isIso`. -/
  adjointIntegralModel_genericFibreReductive :
    AffineGroupHopf.IsReductive (adjointIntegralModel.model.baseChange ℚ)
  /-- The actual local level `G₁(Z_p) <= G₁(Q_p)`. -/
  coverPAdicLevel : PAdicLevel p hp coverGroup
  /-- The actual local level `G(Z_p) <= G(Q_p)`. -/
  adjointPAdicLevel : PAdicLevel p hp adjointGroup
  /-- Compatibility of the two local levels in `Q_p`-points. -/
  pAdicLevelCompatibility :
    coverPAdicLevel.MapsTo adjointPAdicLevel coverToAdjoint
  /-- The actual prime-to-`p` level in `G₁(A_f^p)`. -/
  coverAwayFromPLevel : AwayFromPLevel p hp coverGroup
  /-- The actual prime-to-`p` level in `G(A_f^p)`. -/
  adjointAwayFromPLevel : AwayFromPLevel p hp adjointGroup
  /-- Compatibility of the prime-to-`p` levels. -/
  awayFromPLevelCompatibility :
    coverAwayFromPLevel.MapsTo adjointAwayFromPLevel coverToAdjoint
  /-- The assembled finite-adelic level in `G₁(A_f)`. -/
  coverFiniteAdelicLevel : FiniteAdelicLevel coverGroup
  /-- The assembled finite-adelic level in `G(A_f)`. -/
  adjointFiniteAdelicLevel : FiniteAdelicLevel adjointGroup
  /-- Compatibility of the finite-adelic levels. -/
  finiteAdelicLevelCompatibility :
    coverFiniteAdelicLevel.MapsTo adjointFiniteAdelicLevel coverToAdjoint

namespace CorrectedGoodHodgeCoverSourceData

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {L : GoodEmbeddingBoundary.{v}}

/-- The adjoint datum of a corrected Hodge cover is constructed from its cover
datum by the fixed adjoint-datum operation.  It is not a field selected by the
caller. -/
abbrev adjointDatum (C : CorrectedGoodHodgeCoverSourceData p hp S L) : S.Datum :=
  S.adjointDatum C.coverDatum

/-- **Vasiu §6.5.1.1 a), datum side:** the cover's adjoint datum is the
internally constructed datum, definitionally. -/
theorem coverAdjointDatum_eq (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    S.adjointDatum C.coverDatum = C.adjointDatum := rfl

/-- The carried adjoint morphism bundled as the actual map of Shimura pairs
used throughout Vasiu §6.5.1. -/
noncomputable def coverToAdjointPairMap
    (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    ShimuraPairMap S C.coverGroup C.adjointGroup C.coverDatum C.adjointDatum where
  hom := C.coverToAdjoint
  mapsDatum := C.coverToAdjoint_mapsDatum

/-! ### Consequences that are now theorems -/

/-- The actual adjoint group is reductive because it is isomorphic to the
rational generic fibre of its carried reductive integral model. -/
theorem adjointReductive (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    AffineGroupHopf.IsReductive C.adjointGroup :=
  AffineGroupHopf.IsReductive.of_isIsomorphism
    C.adjointIntegralModel.genericFibreComparison_isIso
    C.adjointIntegralModel_genericFibreReductive

/-- **`F` is unramified at `p`** (Vasiu §6.5.1 b)): a consequence of the actual
number-field datum, not a caller-selected proposition. -/
theorem field_unramifiedAtP (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    IsUnramifiedNumberFieldAt C.totallyRealField.carrier p :=
  C.totallyRealField.unramifiedAtP

/-- The discriminant condition carried by the corrected Hodge cover gives
actual local unramifiedness at every prime of `𝓞_F` above `(p)`. -/
theorem field_primeAbove_isUnramifiedAt
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (P : Ideal (NumberField.RingOfIntegers C.totallyRealField.carrier)) [P.IsPrime]
    (hP : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Algebra.IsUnramifiedAt ℤ P :=
  ringOfIntegers_isUnramifiedAt_of_discr_not_dvd C.field_unramifiedAtP P hP

/-- Equivalently in Vasiu's source notation, each prime above `p` has
ramification index one. -/
theorem field_primeAbove_ramificationIdx_eq_one
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (P : Ideal (NumberField.RingOfIntegers C.totallyRealField.carrier)) [P.IsPrime]
    (hP : P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Ideal.ramificationIdx
        (algebraMap ℤ (NumberField.RingOfIntegers C.totallyRealField.carrier))
        (Ideal.span ({(p : ℤ)} : Set ℤ)) P = 1 :=
  ringOfIntegers_ramificationIdx_eq_one_of_discr_not_dvd
    hp C.field_unramifiedAtP P hP

set_option synthInstance.maxHeartbeats 200000 in
/-- The corrected Hodge cover's actual totally real field supplies the
finite-étale semilocal ring-of-integers extension over the Target-M base
`ℤ_(p)`.  This strengthens the pointwise ramification-index statement to the
arithmetic base-change object used by descent. -/
theorem field_ringOfIntegers_finite_etale_over_intLocalizedAt
    (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    let F := C.totallyRealField.carrier
    let d : ℤ := NumberField.discr F
    let A := Localization.Away d
    let B := Localization
      (Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers F)
        (Submonoid.powers d))
    letI : Algebra A B := localizationAlgebra (Submonoid.powers d)
      (NumberField.RingOfIntegers F)
    letI : Algebra A (IntLocalizedAt p hp) :=
      (discriminantAwayToIntLocalizedAt hp C.field_unramifiedAtP).toAlgebra
    Algebra.Etale (IntLocalizedAt p hp)
        (TensorProduct A (IntLocalizedAt p hp) B) ∧
      Module.Finite (IntLocalizedAt p hp)
        (TensorProduct A (IntLocalizedAt p hp) B) :=
  ringOfIntegers_finite_etale_over_intLocalizedAt_of_discr_not_dvd
    hp C.field_unramifiedAtP

/-- **`F` is totally real** (Vasiu §6.5.1): the actual Mathlib property. -/
theorem field_isTotallyReal (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    NumberField.IsTotallyReal C.totallyRealField.carrier :=
  C.totallyRealField.totallyReal

/-- `[F : ℚ]` is finite and positive. -/
theorem field_finrank_pos (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    0 < Module.finrank ℚ C.totallyRealField.carrier :=
  C.totallyRealField.finrank_pos

/-- **The kernel of `G₁ → G` is the actual centre.**  This is the content of
"`G` is the adjoint group of `G₁`" that is actually expressible: the constructed
kernel closed subgroup equals the given central subgroup. -/
theorem kernel_coverToAdjoint (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    AffineGroupHopf.Hom.kernel C.coverToAdjoint = C.coverCentre :=
  C.coverToAdjoint_isCentralQuotient.1.kernel_eq

/-- **`O(G) ↪ O(G₁)`**: the adjoint morphism is schematically dominant, so the
functions on the adjoint group are functions on the cover. -/
theorem coverToAdjoint_dominant (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    C.coverToAdjoint.IsSchematicallyDominant :=
  C.coverToAdjoint_isCentralQuotient.1.dominant

/-- **Vasiu §6.5.1.1 c) as an equality of subfields of `Qbar`.** -/
theorem reflexField_eq_sup (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    (S.reflexField C.coverDatum).field =
      (S.reflexField C.adjointDatum).field ⊔ (S.toricReflexField C.coverDatum).field :=
  congrArg ReflexNumberField.field C.reflexFieldCompatibility

/-- **`E(G,X) ⊆ E(G₁,X₁)`**, a theorem about actual number fields. -/
theorem reflexField_base_le (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    (S.reflexField C.adjointDatum).field ≤ (S.reflexField C.coverDatum).field := by
  rw [C.reflexField_eq_sup]; exact le_sup_left

/-- **`E(Res_{K/ℚ} 𝔾_m, h_T) ⊆ E(G₁,X₁)`**. -/
theorem toricReflexField_le (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    (S.toricReflexField C.coverDatum).field ≤ (S.reflexField C.coverDatum).field := by
  rw [C.reflexField_eq_sup]; exact le_sup_right

/-- The reflex field of the cover is a number field: this is carried by the
actual codomain `ReflexNumberField`, not assumed. -/
theorem reflexField_finiteDimensional (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    FiniteDimensional ℚ (S.reflexField C.coverDatum).field :=
  (S.reflexField C.coverDatum).finiteDimensional

/-- **Vasiu §5.8.3 (1)** for the corrected carrier: the perfectness half of
goodness is a projection of the definition, not a caller-supplied field. -/
theorem inducesPerfectFormOnLattice (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    C.goodLatticeContext.InducesPerfectFormOnLattice :=
  C.goodLatticeAtP.1

/-- The form `ψ` of the cover is alternating: `(W,ψ)` is a symplectic space in
the sense of Vasiu §2.1. -/
theorem psi_isAlt (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (x : C.goodLatticeContext.W) : C.goodLatticeContext.psi x x = 0 :=
  C.goodLatticeContext.embedding.space.psi_isAlt x

/-- The induced `ℤ_(p)`-form on the lattice is perfect (unimodular) in the
global sense of `VasiuICM.IsPerfectAlternating`. -/
theorem lattice_form_perfect (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    ∃ psiL : LinearMap.BilinForm (IntLocalizedAt p hp) C.goodLatticeContext.lattice,
      Function.Bijective (alternatingPairingMap psiL) := by
  obtain ⟨psiL, hperf, -⟩ := C.inducesPerfectFormOnLattice
  exact ⟨psiL, hperf.perfect⟩

/-- The symplectic embedding `f : G₁(ℚ) → GSp(W,ψ)` is injective: "injective
map" of Vasiu §5.8.3, now about the actual group of rational points of the
actual represented cover group. -/
theorem symplecticEmbedding_injective (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    Function.Injective C.goodLatticeContext.f :=
  C.goodLatticeContext.embedding.f_injective

/-- Pointwise p-adic level compatibility for the actual local levels. -/
theorem pointsMap_mem_adjoint_pAdicLevel
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (g : C.coverGroup.Points (RationalPadicField p hp))
    (hg : g ∈ C.coverPAdicLevel.subgroup) :
    AffineGroupHopf.Hom.pointsMap
        (A := RationalPadicField p hp) C.coverToAdjoint g
      ∈ C.adjointPAdicLevel.subgroup :=
  C.pAdicLevelCompatibility ⟨g, hg, rfl⟩

/-- **The Weil-restriction adjunction on rational points** (Vasiu §6.5.1,
`G = Res_{F/ℚ} G^s`): the actual group `G(ℚ)` is the actual group
`G^s(F ⊗_ℚ ℚ)`. -/
noncomputable def weilRestrictionRationalPointsEquiv
    (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    C.adjointGroup.Points ℚ ≃*
      C.simpleAdjointGroupOverF.Points (C.totallyRealField.carrier ⊗[ℚ] ℚ) :=
  C.isWeilRestriction.pointsEquiv ℚ

/-- **The derived isogeny of 6.5.1.1 b) has actual central kernel.**  In the old
signature `IsIsogeny f` was a caller-chosen predicate implying nothing about
`f`; here it implies an actual scheme-theoretic statement. -/
theorem derivedIsogeny_kernel_isCentral
    (C : CorrectedGoodHodgeCoverSourceData p hp S L)
    (R : AbelianTypeRealization S C.adjointDatum) :
    (AffineGroupHopf.Hom.kernel (C.derivedIsogeny R).1).IsCentral :=
  (C.derivedIsogeny R).2.1.central

/-! ### The source-facing endpoint -/

/-- **Vasiu Theorem 6.5.1.1 on the corrected carrier.**

From the corrected good-Hodge-cover source data one obtains, for the actual
represented groups and actual fields involved:

* a) the adjoint identification `X₁^ad = X`, together with the actual statement
  that the kernel of the actual morphism `G₁ → G` is the actual central closed
  subgroup `Z(G₁)`;
* b) for every abelian-type realization of `X`, an actual morphism
  `G₁^der → G̃₁^der` of represented groups which is an actual central isogeny;
* c) the two containments `E(G,X) ⊆ E(G₁,X₁)` and `E(toric) ⊆ E(G₁,X₁)` of
  actual number fields, *proved* from the compositum identity;
* d) the perfectness half of §5.8.3 for the actual lattice, *proved*, and the
  external half of §5.8.1 for the actual embedding.

Classification: TYPE_FAITHFUL_BLUEPRINT.  The groups, morphisms, subgroups,
kernels, fields, lattices, forms, integral models and levels are actual; the
Shimura-datum vocabulary, reductivity, fppf surjectivity, integral Zariski
reductivity, goodness of the embedding, and the Weil restriction remain
explicitly typed external boundaries, each indexed by the actual objects it
speaks about. -/
theorem vasiu_theorem_6_5_1_1 (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    (S.adjointDatum C.coverDatum = C.adjointDatum ∧
      AffineGroupHopf.Hom.kernel C.coverToAdjoint = C.coverCentre) ∧
    (∀ R : AbelianTypeRealization S C.adjointDatum,
      ∃ φ : AffineGroupHopf.Hom C.coverDerived.toAffineGroup R.derived.toAffineGroup,
        AffineGroupHopf.Hom.IsCentralIsogeny φ) ∧
    ((S.reflexField C.adjointDatum).field ≤ (S.reflexField C.coverDatum).field ∧
      (S.toricReflexField C.coverDatum).field ≤ (S.reflexField C.coverDatum).field) ∧
    (C.goodLatticeContext.InducesPerfectFormOnLattice ∧
      L.IsGoodEmbeddingWithRespectTo C.goodLatticeContext.embedding) :=
  ⟨⟨C.coverAdjointDatum_eq, C.kernel_coverToAdjoint⟩,
    fun R => ⟨(C.derivedIsogeny R).1, (C.derivedIsogeny R).2⟩,
    ⟨C.reflexField_base_le, C.toricReflexField_le⟩,
    ⟨C.inducesPerfectFormOnLattice, C.goodEmbeddingAtP⟩⟩

/-! ### Weak structural consequences of the corrected carrier

The old interpretation in which every geometric word is `True` and every
geometric type is `PUnit` cannot literally instantiate this source datum.  The
theorem below records the represented algebraic objects carried by any
inhabitant.  It is not an anti-degeneracy theorem: the zero-dimensional
satisfiability model below also satisfies these conclusions. -/

/-- Every inhabitant supplies a finite-type coordinate Hopf algebra, a
positive-degree totally real field, a finite-dimensional reflex field, and a
perfect form on its localized lattice.  These are typing and satisfiability
consequences; mathematical nontriviality is imposed later by
`HonestM1Witness`. -/
theorem actual_content (C : CorrectedGoodHodgeCoverSourceData p hp S L) :
    Algebra.FiniteType ℚ C.coverGroup.Coord ∧
    0 < Module.finrank ℚ C.totallyRealField.carrier ∧
    FiniteDimensional ℚ (S.reflexField C.coverDatum).field ∧
    ∃ psiL : LinearMap.BilinForm (IntLocalizedAt p hp) C.goodLatticeContext.lattice,
      Function.Bijective (alternatingPairingMap psiL) :=
  ⟨C.coverGroup.finiteTypeCoord, C.field_finrank_pos, C.reflexField_finiteDimensional,
    C.lattice_form_perfect⟩

end CorrectedGoodHodgeCoverSourceData

/-! ## A represented satisfiability model of the corrected carrier

The model below shows that the interface can be inhabited through represented
Hopf objects, number fields, and symplectic data.  It uses the trivial affine
group `Spec ℚ`, its closed subgroups, `ℤ_(5)`, base change to `ℚ`, and the
zero-dimensional rational symplectic space `(0,0)`.  Consequently this section
is a satisfiability probe, not evidence that the source mathematics needed for
Target M has been constructed. -/

namespace RepresentedHodgeCoverModel

open AffineGroupHopf

/-- The prime of the model; Vasiu §6.4.2 requires `p ≥ 5`. -/
theorem prime_five : Nat.Prime 5 := by norm_num

/-- The actual base ring `ℤ_(5)` of the integral model. -/
abbrev Zp : Type := IntLocalizedAt 5 prime_five

/-- The represented `ℚ`-group of the model: the trivial affine group
`Spec ℚ`, an actual `AffineGroupHopf`. -/
def G : AffineGroupHopf.{0, 0} ℚ := AffineGroupHopf.trivial ℚ

theorem algebraMap_G_surjective : Function.Surjective (algebraMap ℚ G.Coord) :=
  fun x => ⟨x, rfl⟩

theorem subsingleton_G_points (A : Type) [CommRing A] [Algebra ℚ A] :
    Subsingleton (G.Points A) :=
  AffineGroupHopf.ClosedSubgroup.subsingleton_points_of_algebraMap_surjective
    algebraMap_G_surjective A

/-- Two groups with at most one element are isomorphic. -/
def subsingletonMulEquiv {M N : Type*} [Group M] [Group N] [Subsingleton M]
    [Subsingleton N] : M ≃* N where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _

/-- **Morphisms out of a group whose coordinate algebra is a quotient of a
field have finite flat central kernel.**  Everything is actual: centrality is
the functor-of-points condition, finiteness and flatness are those of the
actual coordinate algebra of the actual kernel. -/
theorem hasCentralFiniteFlatKernel_of_algebraMap_surjective {k : Type} [Field k]
    {G' H' : AffineGroupHopf.{0, 0} k} (φ : AffineGroupHopf.Hom G' H')
    (h : Function.Surjective (algebraMap k G'.Coord)) :
    φ.HasCentralFiniteFlatKernel where
  central :=
    AffineGroupHopf.ClosedSubgroup.isCentral_of_subsingleton_points _
      fun A => AffineGroupHopf.ClosedSubgroup.subsingleton_points_of_algebraMap_surjective h A
  finite :=
    Module.Finite.of_surjective (Algebra.linearMap k _)
      (AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective _ h)
  flat := inferInstance

/-- If the structure map `k → A` is surjective and `f : A → k` is a retraction of
it, then `f` is bijective.  This is the model's replacement for the former
caller-chosen fppf predicate: in the trivial model every coordinate algebra in
sight is `k` itself, so the counit really is an isomorphism. -/
theorem bijective_of_algebraMap_surjective {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (f : A → k) (hf : ∀ r : k, f (algebraMap k A r) = r)
    (h : Function.Surjective (algebraMap k A)) : Function.Bijective f := by
  refine Function.bijective_iff_has_inverse.2 ⟨algebraMap k A, ?_, hf⟩
  intro a
  obtain ⟨r, rfl⟩ := h a
  rw [hf]

/-- **The morphism `H' → G'` that factors through `Spec k` is an fppf
epimorphism whenever both coordinate algebras are quotients of `k`.**  Its
coordinate map is `counit` followed by `algebraMap`, and both are bijective. -/
theorem isFppfSurjective_unit_comp_counit {k : Type} [Field k]
    {G' H' : AffineGroupHopf.{0, 0} k}
    (hG : Function.Surjective (algebraMap k G'.Coord))
    (hH : Function.Surjective (algebraMap k H'.Coord)) :
    AffineGroupHopf.Hom.IsFppfSurjective
      (BialgHom.comp (Bialgebra.unitBialgHom k G'.Coord)
        (Bialgebra.counitBialgHom k H'.Coord) : AffineGroupHopf.Hom G' H') := by
  refine AffineGroupHopf.Hom.IsFppfSurjective.of_coord_bijective ?_
  have hc : Function.Bijective
      ((Bialgebra.counitBialgHom k H'.Coord : H'.Coord → k)) :=
    bijective_of_algebraMap_surjective _ (fun r => (Bialgebra.counitAlgHom k H'.Coord).commutes r)
      hH
  have hu : Function.Bijective ((Bialgebra.unitBialgHom k G'.Coord : k → G'.Coord)) := by
    refine ⟨?_, hG⟩
    intro a b hab
    have := congrArg (Bialgebra.counitAlgHom k G'.Coord) hab
    simpa using this
  exact hu.comp hc

/-! ### The actual symplectic datum of the model -/

/-- Every submodule of the zero space is the whole space. -/
theorem punit_submodule_eq_top {R : Type*} [Semiring R] [Module R PUnit]
    (L : Submodule R PUnit) : L = ⊤ :=
  eq_top_iff.mpr fun x _ => (Subsingleton.elim x 0) ▸ L.zero_mem

/-- Every submodule of the zero space is finitely generated. -/
theorem punit_submodule_fg {R : Type*} [Semiring R] [Module R PUnit]
    (L : Submodule R PUnit) : L.FG := by
  refine ⟨∅, ?_⟩
  have h1 : Submodule.span R ((∅ : Finset PUnit) : Set PUnit) = ⊤ :=
    punit_submodule_eq_top _
  rw [h1, punit_submodule_eq_top L]

/-- The zero form on the zero space is perfect alternating. -/
theorem zero_isPerfectAlternating :
    IsPerfectAlternating (0 : LinearMap.BilinForm ℚ PUnit) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro x y _
    exact Subsingleton.elim x y
  · intro f
    refine ⟨0, LinearMap.ext fun y => ?_⟩
    have hy : y = 0 := Subsingleton.elim _ _
    have hf : f y = 0 := by rw [hy, map_zero]
    rw [hf]
    rfl

/-- The actual rational symplectic space of the model: the zero space with the
zero form, which really is a symplectic space in the sense of Vasiu §2.1. -/
def space : SymplecticSpaceContext.{0} 5 prime_five where
  W := PUnit
  psi := 0
  psi_perfectAlternating := zero_isPerfectAlternating

/-- The actual good-lattice context of the model, indexed by the actual group
`G(ℚ)` of rational points of the actual represented group. -/
def goodContext : GoodLatticeSourceContext.{0} 5 prime_five (G.Points ℚ) where
  embedding :=
    { space := space
      f := 1
      f_injective := fun x y _ => (subsingleton_G_points ℚ).elim x y }
  lattice := ⊤
  lattice_isLattice :=
    { fg := punit_submodule_fg _
      spans := punit_submodule_eq_top _ }

instance : Subsingleton goodContext.lattice :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) a.1 b.1)⟩

/-- Condition (1) of Vasiu §5.8.3 holds for the model, as an actual
statement. -/
theorem goodContext_inducesPerfectFormOnLattice :
    goodContext.InducesPerfectFormOnLattice := by
  refine ⟨0, ⟨fun _ => rfl, ?_, ?_⟩, fun x y => ?_⟩
  · intro x y _
    exact Subsingleton.elim x y
  · intro f
    refine ⟨0, LinearMap.ext fun y => ?_⟩
    have hy : y = 0 := Subsingleton.elim _ _
    have hf : f y = 0 := by rw [hy, map_zero]
    rw [hf]
    rfl
  · have hpsi : goodContext.embedding.space.psi = 0 := rfl
    simp [hpsi]

/-! ### The interpreted external boundaries -/

/-- The Shimura-datum boundary, interpreted. -/
noncomputable def shimuraBoundary : ShimuraDatumBoundary.{0} where
  Datum := PUnit
  IsShimuraPair := fun _ _ => True
  IsAdjointAbelianType := fun _ _ => True
  IsHodgeType := fun _ _ => True
  -- Not `fun _ _ => True`: the model interprets "of abelian type" restrictively,
  -- as "the coordinate algebra is a quotient of `ℚ`".  This is what makes the
  -- realizations of the model actually admit the central isogeny of
  -- §6.5.1.1 b), now that fppf surjectivity is an actual condition on the
  -- coordinate map rather than a caller-chosen predicate.
  IsAbelianType := fun G' _ => Function.Surjective (algebraMap ℚ G'.Coord)
  MapsDatum := fun _ _ _ => True
  adjointDatum := id
  reflexField := fun _ => ReflexNumberField.rat
  toricReflexField := fun _ => ReflexNumberField.rat

/-- The good-embedding boundary, interpreted. -/
def embeddingBoundary : GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := fun _ => True
  IsGoodEmbeddingWithRespectTo := fun _ => True

/-! ### The actual integral model at `5` -/

/-- The comparison morphism of the model's integral group scheme: the unit of
the actual base-changed coordinate algebra `ℚ ⊗_{ℤ_(5)} ℤ_(5)`. -/
noncomputable def comparison :
    AffineGroupHopf.Hom ((AffineGroupHopf.trivial Zp).baseChange ℚ) G :=
  Bialgebra.unitBialgHom ℚ ((AffineGroupHopf.trivial Zp).baseChange ℚ).Coord

theorem comparison_apply (z : ℚ) :
    comparison z = algebraMap ℚ ((AffineGroupHopf.trivial Zp).baseChange ℚ).Coord z := rfl

theorem comparison_isIso : comparison.IsIsomorphism := by
  set hrid := Algebra.TensorProduct.rid Zp ℚ ℚ with hridDef
  have key : ∀ z : ℚ, hrid (comparison z) = z := by
    intro z
    rw [comparison_apply]
    simpa using hrid.commutes z
  constructor
  · intro x y hxy
    have h := congrArg hrid hxy
    rwa [key, key] at h
  · intro t
    refine ⟨hrid t, ?_⟩
    exact hrid.injective (key (hrid t))

/-- The actual integral model at `5` of the model's `ℚ`-group: the trivial
affine group over the actual ring `ℤ_(5)`, whose actual base change to `ℚ` is
actually isomorphic to `G`. -/
noncomputable def integralModel : IntegralModelAtP 5 prime_five G where
  model := AffineGroupHopf.trivial Zp
  modelReductive := trivial_isReductive Zp
  genericFibreComparison := comparison
  genericFibreComparison_isIso := comparison_isIso

/-! ### The model itself -/

/-- The rational-points side of the model's Weil-restriction datum: both point
groups are actual groups with at most one element, so the actual adjunction
isomorphism exists. -/
noncomputable def modelWeilPointsEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    G.Points B ≃*
      (AffineGroupHopf.trivial (TotallyRealUnramifiedField.rat prime_five).carrier).Points
        ((TotallyRealUnramifiedField.rat prime_five).carrier ⊗[ℚ] B) := by
  haveI := subsingleton_G_points B
  haveI : Subsingleton
      ((AffineGroupHopf.trivial (TotallyRealUnramifiedField.rat prime_five).carrier).Points
        ((TotallyRealUnramifiedField.rat prime_five).carrier ⊗[ℚ] B)) :=
    AffineGroupHopf.ClosedSubgroup.subsingleton_points_of_algebraMap_surjective
      (G := AffineGroupHopf.trivial (TotallyRealUnramifiedField.rat prime_five).carrier)
      (fun x => ⟨x, rfl⟩) _
  exact subsingletonMulEquiv

/-- **The corrected good-Hodge-cover source data, inhabited by actual
objects.**  Anti-vacuity witness for
`VasiuICM.CorrectedGoodHodgeCoverSourceData`: the groups are actual Hopf
objects over the actual rings `ℚ` and `ℤ_(5)`, the field `F` is the actual
number field `ℚ`, the reflex fields are actual finite subextensions of `ℚ`, the
symplectic datum is an actual rational symplectic space with an actual lattice,
and the levels are actual subgroups of actual point groups. -/
noncomputable def data :
    CorrectedGoodHodgeCoverSourceData 5 prime_five shimuraBoundary embeddingBoundary where
  five_le_p := le_rfl
  adjointGroup := G
  adjointIsShimuraPair := trivial
  adjointIsAdjointAbelianType := trivial
  totallyRealField := TotallyRealUnramifiedField.rat prime_five
  simpleAdjointGroupOverF :=
    AffineGroupHopf.trivial (TotallyRealUnramifiedField.rat prime_five).carrier
  isWeilRestriction :=
    { pointsEquiv := fun B i j => @modelWeilPointsEquiv B i j
      pointsEquiv_natural := by
        intro B C _ _ _ _ f x
        haveI : Subsingleton
            ((AffineGroupHopf.trivial
              (TotallyRealUnramifiedField.rat prime_five).carrier).Points
              ((TotallyRealUnramifiedField.rat prime_five).carrier ⊗[ℚ] C)) :=
          AffineGroupHopf.ClosedSubgroup.subsingleton_points_of_algebraMap_surjective
            (G := AffineGroupHopf.trivial
              (TotallyRealUnramifiedField.rat prime_five).carrier)
            (fun y => ⟨y, rfl⟩) _
        exact Subsingleton.elim _ _ }
  coverGroup := G
  coverDatum := PUnit.unit
  coverIsShimuraPair := trivial
  coverIsHodgeType := trivial
  coverToAdjoint := AffineGroupHopf.Hom.id G
  coverToAdjoint_mapsDatum := trivial
  coverCentre := AffineGroupHopf.ClosedSubgroup.trivialSubgroup G
  coverCentre_isCentral := AffineGroupHopf.ClosedSubgroup.trivialSubgroup_isCentral G
  coverToAdjoint_isCentralQuotient :=
    ⟨⟨rfl, fun _ _ h => h⟩, AffineGroupHopf.Hom.IsFppfSurjective.id G⟩
  coverDerived := AffineGroupHopf.ClosedSubgroup.whole G
  derivedIsogeny := fun R =>
    ⟨BialgHom.comp
        (Bialgebra.unitBialgHom ℚ
          (AffineGroupHopf.ClosedSubgroup.whole G).toAffineGroup.Coord)
        (Bialgebra.counitBialgHom ℚ R.derived.toAffineGroup.Coord),
      ⟨hasCentralFiniteFlatKernel_of_algebraMap_surjective _
        (AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective _
          algebraMap_G_surjective),
        isFppfSurjective_unit_comp_counit
          (AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective _
            algebraMap_G_surjective)
          (AffineGroupHopf.ClosedSubgroup.algebraMap_toAffineGroup_surjective _
            R.isAbelianType)⟩⟩
  reflexFieldCompatibility := (ReflexNumberField.composite_idem _).symm
  goodLatticeContext := goodContext
  goodLatticeAtP := ⟨goodContext_inducesPerfectFormOnLattice, trivial⟩
  goodEmbeddingAtP := trivial
  coverIntegralModel := integralModel
  adjointIntegralModel := integralModel
  adjointIntegralModel_genericFibreReductive :=
    trivial_baseChange_isReductive Zp ℚ
  coverPAdicLevel := PAdicLevel.top
  adjointPAdicLevel := PAdicLevel.top
  pAdicLevelCompatibility := by
    simp [PAdicLevel.MapsTo, PAdicLevel.top]
  coverAwayFromPLevel := AwayFromPLevel.top
  adjointAwayFromPLevel := AwayFromPLevel.top
  awayFromPLevelCompatibility := by
    simp [AwayFromPLevel.MapsTo, AwayFromPLevel.top]
  coverFiniteAdelicLevel := FiniteAdelicLevel.top
  adjointFiniteAdelicLevel := FiniteAdelicLevel.top
  finiteAdelicLevelCompatibility := by
    simp [FiniteAdelicLevel.MapsTo, FiniteAdelicLevel.top]

/-- **The corrected carrier is inhabited by actual objects, and the endpoint
applies to it.**  Anti-vacuity: `vasiu_theorem_6_5_1_1` is not a statement about
an empty type. -/
theorem endpoint_holds :
    ∃ C : CorrectedGoodHodgeCoverSourceData 5 prime_five shimuraBoundary embeddingBoundary,
      (shimuraBoundary.reflexField C.adjointDatum).field ≤
        (shimuraBoundary.reflexField C.coverDatum).field :=
  ⟨data, data.reflexField_base_le⟩

end RepresentedHodgeCoverModel

/-! ## Regression guards for the inversion

The corrected carrier must not silently regrow the caller-chosen vocabulary of
`HodgeCoverTheory`.  The fixtures below record, as checked error messages, that
the replaced fields do not exist on the new structure. -/

section InversionRegression

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.CoverGroup`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.CoverGroup

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.IntegralModel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.IntegralModel

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.HyperspecialLevel`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.HyperspecialLevel

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.IsIsogeny`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.IsIsogeny

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.IsCentralExtension`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.IsCentralExtension

/--
error: Unknown constant `VasiuICM.CorrectedGoodHodgeCoverSourceData.IsUnramified`
-/
#guard_msgs in
#check @VasiuICM.CorrectedGoodHodgeCoverSourceData.IsUnramified

end InversionRegression

end VasiuICM

#print axioms VasiuICM.CorrectedGoodHodgeCoverSourceData.vasiu_theorem_6_5_1_1
#print axioms VasiuICM.CorrectedGoodHodgeCoverSourceData.actual_content
#print axioms VasiuICM.RepresentedHodgeCoverModel.endpoint_holds
