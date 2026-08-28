import RequestProject.Conditional.GoodHodgeCoverClassicalCases

/-!
# Finite products of simple classical good Hodge covers

This file formalizes the finite-factor reduction in Vasiu §6.5.1.  A
`ClassicalAdjointFactorization` is a nonempty finite binary tree.  Its leaves are
actual simple classical source packages and every internal node records the
actual product datum, prime compatibility, integral model, and hyperspecial
level.  Thus the indexed datum at the root is definitionally the full adjoint
datum; no already-constructed cover is included in the factorization.
-/

namespace VasiuICM

universe u

/-- **Named standard interfaces at one simple classical leaf** of Claim 5.9.5.
These are the candidate-indexed Deligne, adjoint, reflex, representation,
integral-model, PEL, and central-extension results used by
`goodHodgeCover_simpleClassical` for *this* source package `U`.  The package
contains no final cover.

This structure replaces the former universally quantified
`SimpleClassicalGoodCoverTheoremInterfaces`, which demanded the same conclusions
for *every* source package of the theory and is therefore uninhabited whenever
the theory admits a package with a degenerate alternating form; see
`Moonenv.TrivialModel.simpleClassicalInterfaces_isEmpty`.  Attaching the
interfaces to the individual leaf removes that vacuity. -/
structure SimpleClassicalLeafTheorems (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A) where
  commonH : ∀ h : IsCommonClassicalCase U.dynkinType,
    ClassicalAdjointHodgeTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonR : ∀ h : IsCommonClassicalCase U.dynkinType,
    ClassicalRepresentationTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonI : ∀ h : IsCommonClassicalCase U.dynkinType,
    ClassicalIntegralModelTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonC : ∀ h : IsCommonClassicalCase U.dynkinType,
    CommonCentralExtensionTheorem T A U h
  aH : ∀ h : IsANontrivialCase U.dynkinType,
    ClassicalAdjointHodgeTheorems T A U (constructANontrivialCandidate T A U h)
  aR : ∀ h : IsANontrivialCase U.dynkinType,
    ClassicalRepresentationTheorems T A U (constructANontrivialCandidate T A U h)
  aI : ∀ h : IsANontrivialCase U.dynkinType,
    ClassicalIntegralModelTheorems T A U (constructANontrivialCandidate T A U h)
  aC : ∀ h : IsANontrivialCase U.dynkinType,
    ANontrivialCentralExtensionTheorem T A U h

/-- **Good cover of one simple classical leaf**, from that leaf's own named
interfaces. -/
def goodHodgeCover_leaf (T : HodgeCoverTheory.{u})
    (A : AdjointAbelianShimuraDatumAtPrime T)
    (U : ClassicalSourceRepresentationPackage T A)
    (L : SimpleClassicalLeafTheorems T A U) : GoodHodgeCoverData T A :=
  goodHodgeCover_simpleClassical T A U L.commonH L.commonR L.commonI L.commonC
    L.aH L.aR L.aI L.aC

/-- **Nonempty finite classical adjoint factorization for Vasiu §6.5.1.**
The `simple` constructor is one actual simple classical factor.  The `product`
constructor is the source-level product identification, including its prime,
Hodge-datum, unramified integral-model, and hyperspecial compatibility data.
The group at a product node is the actual product group, rather than a mere
equivalence of underlying types. -/
inductive ClassicalAdjointFactorization (T : HodgeCoverTheory.{u}) :
    AdjointAbelianShimuraDatumAtPrime T → Type (u + 1)
  | simple {A : AdjointAbelianShimuraDatumAtPrime T}
      (source : ClassicalSourceRepresentationPackage T A)
      (leafTheorems : SimpleClassicalLeafTheorems T A source) :
      ClassicalAdjointFactorization T A
  | product {A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T}
      (left : ClassicalAdjointFactorization T A₁)
      (right : ClassicalAdjointFactorization T A₂)
      (samePrime : A₁.p = A₂.p)
      (datumProductIdentification :
        T.IsHodgeDatum (A₁.Group × A₂.Group) (T.DatumProduct A₁.Datum A₂.Datum))
      (integralModel : T.IntegralModel (A₁.Group × A₂.Group) A₁.p)
      (unramified : T.IsUnramified A₁.p integralModel)
      (hyperspecial : T.HyperspecialLevel (A₁.Group × A₂.Group) A₁.p) :
      ClassicalAdjointFactorization T
        (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime
          datumProductIdentification integralModel unramified hyperspecial)

/-- **QUARANTINED (no longer used by any endpoint).**  The former universally
quantified form of the simple-leaf interfaces: it demands the candidate-indexed
Deligne, adjoint, reflex, representation, integral-model, PEL and
central-extension conclusions for *every* adjoint datum and *every* source
package of the theory.

That is unsatisfiable: `ClassicalRepresentationTheorems` asserts, among other
things, that the caller's alternating form is perfect, and a theory admitting a
source package with a degenerate form therefore admits no inhabitant of this
structure.  `Moonenv.TrivialModel.simpleClassicalInterfaces_isEmpty` proves
`IsEmpty (SimpleClassicalGoodCoverTheoremInterfaces trivialTheory)`.  Any
endpoint taking this package as a hypothesis was vacuously conditional.

It is retained only as the object of that emptiness theorem.  The live interface
is the per-leaf `SimpleClassicalLeafTheorems`, carried by the `simple`
constructor of `ClassicalAdjointFactorization`. -/
structure SimpleClassicalGoodCoverTheoremInterfaces (T : HodgeCoverTheory.{u}) where
  commonH : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsCommonClassicalCase U.dynkinType),
    ClassicalAdjointHodgeTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonR : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsCommonClassicalCase U.dynkinType),
    ClassicalRepresentationTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonI : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsCommonClassicalCase U.dynkinType),
    ClassicalIntegralModelTheorems T A U (constructCommonClassicalCandidate T A U h)
  commonC : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsCommonClassicalCase U.dynkinType),
    CommonCentralExtensionTheorem T A U h
  aH : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsANontrivialCase U.dynkinType),
    ClassicalAdjointHodgeTheorems T A U (constructANontrivialCandidate T A U h)
  aR : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsANontrivialCase U.dynkinType),
    ClassicalRepresentationTheorems T A U (constructANontrivialCandidate T A U h)
  aI : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsANontrivialCase U.dynkinType),
    ClassicalIntegralModelTheorems T A U (constructANontrivialCandidate T A U h)
  aC : ∀ (A : AdjointAbelianShimuraDatumAtPrime T)
      (U : ClassicalSourceRepresentationPackage T A)
      (h : IsANontrivialCase U.dynkinType),
    ANontrivialCentralExtensionTheorem T A U h

/-- **Exact iterated quasi-product interfaces for Vasiu §6.5.1.**  At each
internal factorization node this supplies the actual Hodge quasi-product and
then the fixed-semantic Deligne/reflex/integral/central-extension theorem for
that same quasi-product. -/
structure IteratedHodgeQuasiProductTheoremInterfaces (T : HodgeCoverTheory.{u}) where
  quasiProduct : ∀ (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
      (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂),
    HodgeQuasiProductConstruction T A₁ A₂ C₁ C₂
  productTheorems : ∀ (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
      (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂)
      (samePrime : A₁.p = A₂.p)
      (hDatum : T.IsHodgeDatum (A₁.Group × A₂.Group)
        (T.DatumProduct A₁.Datum A₂.Datum))
      (model : T.IntegralModel (A₁.Group × A₂.Group) A₁.p)
      (hmodel : T.IsUnramified A₁.p model)
      (level : T.HyperspecialLevel (A₁.Group × A₂.Group) A₁.p),
    ProductReflexAndIsogenyTheorem T A₁ A₂ C₁ C₂
      (quasiProduct A₁ A₂ C₁ C₂)
      (adjointAbelianShimuraDatumAtPrime_product T A₁ A₂ samePrime
        hDatum model hmodel level)
  /-- **Vasiu §4.3.17, Segre step.**  At every factorization node the two
  similitude characters agree along the quasi-product identification, which is
  what makes the Segre map land in `GSp(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)`.  This is the
  defining property of a Hodge quasi-product, supplied here as a source
  interface. -/
  segreCompatible : ∀ (A₁ A₂ : AdjointAbelianShimuraDatumAtPrime T)
      (C₁ : GoodHodgeCoverData T A₁) (C₂ : GoodHodgeCoverData T A₂)
      (samePrime : A₁.p = A₂.p),
    SegreCompatible C₁.goodLatticeContext.embedding
      ((C₂.goodLatticeContext.castPrime (hq := A₁.p_prime) samePrime.symm).embedding)
      (quasiProduct A₁ A₂ C₁ C₂).productGroupEquiv

/-- **Finite-product good-cover theorem for Vasiu Claim 5.9.5.**  It constructs
one simple classical cover at every leaf, from the interfaces carried by that
leaf, and folds the verified binary linear product construction over the
nonempty finite factor tree.  It assumes only those per-leaf interfaces and the
exact quasi-product interfaces, never the final full cover. -/
noncomputable def goodHodgeCover_finiteProduct
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    GoodHodgeCoverData T A := by
  induction F with
  | simple U L =>
      exact goodHodgeCover_leaf T _ U L
  | @product A₁ A₂ left right samePrime hDatum model hmodel level C₁ C₂ =>
      exact goodHodgeCover_product T A₁ A₂ samePrime C₁ C₂
        (P.quasiProduct A₁ A₂ C₁ C₂) hDatum model hmodel level
        (P.productTheorems A₁ A₂ C₁ C₂ samePrime hDatum model hmodel level)
        (P.segreCompatible A₁ A₂ C₁ C₂ samePrime)

end VasiuICM

#print axioms VasiuICM.goodHodgeCover_finiteProduct
