import RequestProject.Conditional.HodgeCoverTheory
import RequestProject.Concrete.TotallyRealSourceField

/-!
# Fixed-semantic good Hodge covers and quasi-products

This file formalizes the product construction in Vasiu §6.5.1.  All geometric
meanings are fixed by `HodgeCoverTheory` before either input cover or the output
cover is chosen.  The quasi-product group/datum and standard geometric product
facts remain exact source interfaces; the carrier, form, lattice, and product
embedding are constructed in Lean.
-/

namespace VasiuICM

universe u

/-- **Weil-restriction source data in Vasiu §6.5.1**, indexed by the actual
adjoint factor in one fixed Hodge-cover theory.

After the product reduction the source writes a simple adjoint group as
`G = Res_{F/ℚ} G^s` with `F` totally real and `G^s` absolutely simple adjoint,
and unramifiedness of `G` over `ℚ_p` forces `F` to be unramified at `p`.

**Source-type repair (cheap cluster).**  The field side is no longer
caller-selected.  The former fields

```lean
F : Type u
IsTotallyReal : Type u → Prop
IsUnramifiedNumberFieldAt : Type u → ℕ → Prop
```

were an arbitrary type with two predicates on arbitrary types, which cannot mean
total reality or unramifiedness.  They are replaced by the single field
`field : TotallyRealUnramifiedField A.p`, whose conditions are the Mathlib
notions `Field`, `NumberField`, `NumberField.IsTotallyReal` and the actual
statement `VasiuICM.IsUnramifiedNumberFieldAt` (`p ∤ d_F`).

**Still external, and deliberately so:** absolute simplicity of the adjoint
group over `F` and the Weil restriction itself.  Both need an algebraic-group
carrier, which this repository does not yet have
(`Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`).  They are, however, no longer
detached from the field: `weilRestriction` is an operation of *this* structure,
whose field `field` is the actual `F`, and the comparison with `A.Group` is now
a group isomorphism rather than a bare equivalence of types. -/
structure GoodHodgeCoverWeilRestrictionSource
    (T : HodgeCoverTheory.{u}) (A : AdjointAbelianShimuraDatumAtPrime T) where
  /-- **Vasiu §6.5.1**: the totally real number field `F`, unramified at `p`.  An
  actual number field, not an arbitrary type. -/
  field : TotallyRealUnramifiedField.{u} A.p
  /-- The absolutely simple adjoint group `G^s` over `F`, as a group of
  points. -/
  SimpleAdjointGroupOverF : Type u
  /-- `G^s` is a group. -/
  simpleAdjointGroup : Group SimpleAdjointGroupOverF
  /-- **External**: absolute simplicity of the adjoint group over `F`.  It is a
  predicate of *this* structure, hence indexed by the actual field `field`;
  stating it internally needs the algebraic-group carrier. -/
  IsAbsolutelySimpleAdjointOverF : (H : Type u) → [Group H] → Prop
  /-- `G^s` is absolutely simple adjoint over `F`. -/
  simpleAbsolutelySimpleAdjoint :
    letI := simpleAdjointGroup
    IsAbsolutelySimpleAdjointOverF SimpleAdjointGroupOverF
  /-- **External**: the Weil restriction `Res_{F/ℚ}` of an `F`-group, as an
  operation of this structure (so it is tied to `field`).  The actual Weil
  restriction of an algebraic group is blocked on the group carrier. -/
  weilRestriction : Type u → Type u
  /-- The Weil restriction is again a group. -/
  weilRestrictionGroup : (H : Type u) → [Group H] → Group (weilRestriction H)
  /-- **Vasiu §6.5.1**: `G = Res_{F/ℚ} G^s`, as an isomorphism of groups. -/
  groupAsWeilRestriction :
    letI := simpleAdjointGroup
    letI := weilRestrictionGroup SimpleAdjointGroupOverF
    A.Group ≃* weilRestriction SimpleAdjointGroupOverF

attribute [instance] GoodHodgeCoverWeilRestrictionSource.simpleAdjointGroup

namespace GoodHodgeCoverWeilRestrictionSource

variable {T : HodgeCoverTheory.{u}} {A : AdjointAbelianShimuraDatumAtPrime T}

/-- The underlying number field `F` of the source datum. -/
abbrev F (S : GoodHodgeCoverWeilRestrictionSource T A) : Type u := S.field.carrier

/-- **`F` is unramified at `p`** — now a consequence of the typed field datum,
not a caller-selected proposition. -/
theorem field_unramifiedAtP (S : GoodHodgeCoverWeilRestrictionSource T A) :
    IsUnramifiedNumberFieldAt S.F A.p := S.field.unramifiedAtP

/-- **`F` is totally real** — the Mathlib property, carried as an instance. -/
theorem field_isTotallyReal (S : GoodHodgeCoverWeilRestrictionSource T A) :
    NumberField.IsTotallyReal S.F := S.field.totallyReal

/-- `F` is a number field, so `[F : ℚ]` is finite and positive. -/
theorem field_finrank_pos (S : GoodHodgeCoverWeilRestrictionSource T A) :
    0 < Module.finrank ℚ S.F := S.field.finrank_pos

end GoodHodgeCoverWeilRestrictionSource

/-- **Fixed-semantic product source datum in Vasiu §6.5.1.**  The Hodge,
unramifiedness, and hyperspecial facts use `T`; they are not predicates invented
by this constructor. -/
def adjointAbelianShimuraDatumAtPrime_product
    (T : HodgeCoverTheory.{u})
    (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
    (_samePrime : A₁.p = A₂.p)
    (hDatum : T.IsHodgeDatum (A₁.Group × A₂.Group) (T.DatumProduct A₁.Datum A₂.Datum))
    (model : T.IntegralModel (A₁.Group × A₂.Group) A₁.p)
    (hmodel : T.IsUnramified A₁.p model)
    (level : T.HyperspecialLevel (A₁.Group × A₂.Group) A₁.p) :
    AdjointAbelianShimuraDatumAtPrime T where
  Group := A₁.Group × A₂.Group
  group := inferInstance
  Datum := T.DatumProduct A₁.Datum A₂.Datum
  p := A₁.p
  p_prime := A₁.p_prime
  five_le_p := A₁.five_le_p
  isAdjointAbelianDatum := hDatum
  unramifiedIntegralModel := model
  unramifiedAtP := hmodel
  hyperspecialLevel := level

/-- **Exact Hodge quasi-product group/datum interface** from Vasiu §6.5.1.
Every operation and predicate in its conclusion is the one fixed by `T`. -/
structure HodgeQuasiProductConstruction
    (T : HodgeCoverTheory.{u})
    (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
    (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂) where
  ProductCoverGroup : Type u
  productCoverGroup : Group ProductCoverGroup
  ProductCoverDatum : T.ShimuraDatum
  productGroupEquiv : ProductCoverGroup ≃* (C₁.CoverGroup × C₂.CoverGroup)
  hodgeQuasiProduct : T.IsHodgeDatum ProductCoverGroup ProductCoverDatum
  adjointGroupIso : T.AdjointGroup ProductCoverGroup ≃* (A₁.Group × A₂.Group)
  adjointDatum_eq : T.AdjointDatum ProductCoverDatum = T.DatumProduct A₁.Datum A₂.Datum

attribute [instance] HodgeQuasiProductConstruction.productCoverGroup

/-- **Exact Deligne/reflex/integral compatibility interface** for the actual
quasi-product objects.  Its properties are all fixed by `T`, and it contains no
custom output predicate. -/
structure ProductReflexAndIsogenyTheorem
    (T : HodgeCoverTheory.{u})
    (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
    (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂)
    (Q : HodgeQuasiProductConstruction T A₁ A₂ C₁ C₂)
    (Aprod : AdjointAbelianShimuraDatumAtPrime T) where
  UniversalAbelianRealization : Type u
  realizationGroup : UniversalAbelianRealization → Type u
  realizationGroupInst : ∀ B, Group (realizationGroup B)
  productDerivedIsogeny : ∀ B,
    T.DerivedGroup Q.ProductCoverGroup →* T.DerivedGroup (realizationGroup B)
  deligneUniversalIsogeny : ∀ B, T.IsIsogeny (productDerivedIsogeny B)
  /-- **Vasiu §6.5.1.1(c)** for the quasi-product: `E(product cover)` is the
  actual compositum, inside the fixed algebraic closure of `ℚ`, of the reflex
  field of the adjoint datum and the toric reflex field. -/
  reflexFieldCompatibility :
    T.ReflexField Q.ProductCoverDatum =
      ReflexNumberField.composite (T.ReflexField Aprod.Datum)
        (T.ToricReflexField Q.ProductCoverDatum)
  integralProductModel : T.IntegralModel Q.ProductCoverGroup Aprod.p
  integralProductModel_spec : T.IsIntegralModel Aprod.p integralProductModel
  unramifiedProductAtP : T.IsUnramified Aprod.p integralProductModel
  productHyperspecialLevel : T.HyperspecialLevel Q.ProductCoverGroup Aprod.p
  hyperspecialCompatibility :
    T.IsLevelCompatible productHyperspecialLevel Aprod.hyperspecialLevel
  CentralExtensionTarget : Type u
  centralExtensionTargetGroup : Group CentralExtensionTarget
  centralExtensionMap : Q.ProductCoverGroup →* CentralExtensionTarget
  centralExtension_spec : T.IsCentralExtension centralExtensionMap

attribute [instance] ProductReflexAndIsogenyTheorem.realizationGroupInst
attribute [instance] ProductReflexAndIsogenyTheorem.centralExtensionTargetGroup

/-- **Internal Segre result for Vasiu §6.5.1:** a transported product of two
injective group homomorphisms is injective. -/
theorem segreEmbedding_injective
    {G₁ G₂ H₁ H₂ P : Type u} [Group G₁] [Group G₂] [Group H₁] [Group H₂] [Group P]
    (e : P ≃* (G₁ × G₂)) (f₁ : G₁ →* H₁) (f₂ : G₂ →* H₂)
    (h₁ : Function.Injective f₁) (h₂ : Function.Injective f₂) :
    Function.Injective ((MonoidHom.prodMap f₁ f₂).comp e.toMonoidHom) := by
  intro x y h
  apply e.injective
  apply Prod.ext
  · apply h₁
    exact congrArg Prod.fst h
  · apply h₂
    exact congrArg Prod.snd h

/-- **Vasiu §6.5.1 product construction with fixed semantics.**

After the cluster-2 architecture inversion the output's good-lattice datum is
the *constructed* Segre context `ctx₁.segre ctx₂` — the direct-sum symplectic
space `(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)`, the Segre embedding of the quasi-product group, and
the product lattice `L₁ × L₂` — not a caller-chosen one.  Its goodness in the
sense of Vasiu §5.8.3 is obtained from
`HodgeCoverTheory.isGoodLatticeWithRespectTo_segre`, whose perfectness half is
*proved* (`InducesPerfectFormOnLattice.segre`, ultimately
`VasiuICM.IsPerfectAlternating.directSum`) and only whose integral
Zariski-closure half is imported from the ambient theory.  Goodness of the
product embedding in the sense of §5.8.1 comes from the ambient theory's
`goodEmbedding_segre` (Vasiu §4.3.17).

The hypothesis `segreCompatible` is the Hodge quasi-product condition: along
`Q.productGroupEquiv` the two similitude characters agree, which is exactly
what makes the Segre map land in `GSp(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)`. -/
def goodHodgeCover_product
    (T : HodgeCoverTheory.{u})
    (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
    (samePrime : A₁.p = A₂.p)
    (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂)
    (Q : HodgeQuasiProductConstruction T A₁ A₂ C₁ C₂)
    (hDatum : T.IsHodgeDatum (A₁.Group × A₂.Group) (T.DatumProduct A₁.Datum A₂.Datum))
    (sourceModel : T.IntegralModel (A₁.Group × A₂.Group) A₁.p)
    (sourceUnramified : T.IsUnramified A₁.p sourceModel)
    (sourceLevel : T.HyperspecialLevel (A₁.Group × A₂.Group) A₁.p)
    (R : ProductReflexAndIsogenyTheorem T A₁ A₂ C₁ C₂ Q
      (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime hDatum
        sourceModel sourceUnramified sourceLevel))
    (segreCompatible : SegreCompatible C₁.goodLatticeContext.embedding
      ((C₂.goodLatticeContext.castPrime (hq := A₁.p_prime) samePrime.symm).embedding)
      Q.productGroupEquiv) :
    GoodHodgeCoverData T
      (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime hDatum
        sourceModel sourceUnramified sourceLevel) := by
  let ctx₂ := C₂.goodLatticeContext.castPrime (hq := A₁.p_prime) samePrime.symm
  have hgood₂ : T.IsGoodLatticeWithRespectTo ctx₂ :=
    T.isGoodLatticeWithRespectTo_castPrime _ samePrime.symm C₂.goodLatticeAtP
  have hemb₂ : T.IsGoodEmbeddingWithRespectTo ctx₂.embedding := by
    rw [GoodLatticeSourceContext.castPrime_embedding]
    exact T.isGoodEmbeddingWithRespectTo_castPrime _ samePrime.symm C₂.goodEmbeddingAtP
  refine {
    CoverGroup := Q.ProductCoverGroup, coverGroup := Q.productCoverGroup,
    CoverDatum := Q.ProductCoverDatum, isHodgeDatum := Q.hodgeQuasiProduct,
    adjointGroupIso := Q.adjointGroupIso, adjointDatum_eq := Q.adjointDatum_eq,
    AbelianRealization := R.UniversalAbelianRealization,
    realizationGroup := R.realizationGroup, realizationGroupInst := R.realizationGroupInst,
    derivedIsogeny := R.productDerivedIsogeny,
    derivedIsogeny_spec := R.deligneUniversalIsogeny,
    reflexFieldCompatibility := R.reflexFieldCompatibility, IntegralModelAtP := R.integralProductModel,
    integralModel_spec := R.integralProductModel_spec, unramifiedAtP := R.unramifiedProductAtP,
    hyperspecialLevel := R.productHyperspecialLevel,
    hyperspecialCompatibility := R.hyperspecialCompatibility,
    goodLatticeContext :=
      C₁.goodLatticeContext.segre ctx₂ Q.productGroupEquiv segreCompatible,
    goodLatticeAtP := T.isGoodLatticeWithRespectTo_segre Q.productGroupEquiv
      segreCompatible C₁.goodLatticeAtP hgood₂,
    goodEmbeddingAtP := T.goodEmbedding_segre _ _ Q.productGroupEquiv segreCompatible
      C₁.goodEmbeddingAtP hemb₂,
    CentralExtensionTarget := R.CentralExtensionTarget,
    centralExtensionTargetGroup := R.centralExtensionTargetGroup,
    centralExtensionMap := R.centralExtensionMap,
    centralExtension_spec := R.centralExtension_spec }

end VasiuICM

#print axioms VasiuICM.segreEmbedding_injective
#print axioms VasiuICM.goodHodgeCover_product
