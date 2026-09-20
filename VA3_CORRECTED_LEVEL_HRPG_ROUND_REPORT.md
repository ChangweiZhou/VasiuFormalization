# Round report — Va3 6.2.3's fields `H`, `R`, `P`, `G` at the corrected compact open subgroup `H₀⁺`

Mathematical checkpoint 2026-09-17.  Everything below stated as a theorem or a
construction is machine-checked: each new module builds, the whole library
builds, there is no `sorry`, and every new endpoint depends only on `propext`,
`Classical.choice`, `Quot.sound`.  Everything not formalized is marked
explicitly.

## Starting position

Round 1 had constructed the actual level-three determinant (deck) character
`standardModularDeckCharacter`, the adelic deck lift `δ`, the corrected compact
open subgroup `H₀⁺ = ⟨K(3), δ⟩`, the finite order-two quotient
`H₀⁺/K(3) ≃ ℤ/2`, and the integral deck quotient of the level-three model with
its generic-fibre identification with the adjoint object.  The source fields
`H`, `R`, `P` were still implemented at the principal level `K(3)`, where the
field `G` is provably impossible (`va3GFull_isEmpty`).

## New modules

| module | content |
| --- | --- |
| `RequestProject/Vasiu/StandardModularVa3CorrectedHeckeStabilizer.lean` | Part A — the field `H` at `H₀⁺` |
| `RequestProject/Vasiu/StandardModularVa3CorrectedCompactQuotient.lean` | Part B — the field `R` as the two-stage quotient |
| `RequestProject/Vasiu/StandardModularVa3CorrectedFiniteAdelicMap.lean` | Part C — the field `P` and the explicit ambient finite level |
| `RequestProject/Vasiu/StandardModularVa3CorrectedGenericEmbedding.lean` | Parts D, E — the field `G` and the disappearance of the obstruction |
| `RequestProject/Conditional/FiniteLevelTwoStageQuotient.lean` | general two-stage quotient theory ([Va3, §3.4.5]) |
| `RequestProject/Vasiu/StandardModularVa3CorrectedFullCarrierBridge.lean` | Part F — the corrected quotient inside the full prime-to-`p` tower |
| `RequestProject/Vasiu/StandardModularVa3CorrectedProducer.lean` | accounting — the restored ledger |

## Part A — the corrected `H`

`va3TargetComponentStabilizerDataHCorrected` keeps the ambient group
`G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` and the full ambient action (class-set relabelling
times the deck part through the *constructed* character), and replaces only the
compact open subgroup by `H₀⁺`, compact and open by
`correctedCompactOpen_isCompact` / `correctedCompactOpen_isOpen`.  The
class-set calculation is used only for the component question (one component,
so the stabilizer is the whole group).

The action is **not** concluded to be trivial:

* `va3HCorrected_deckLift_genericAction_ne_one` — `δ ∈ 𝒽₀` acts on the selected
  component by a non-identity automorphism;
* `va3HCorrected_descendedStabilizerAction_ne_one` — and therefore also on the
  Mumford-descended integral component `𝒞_p`.

## Part B — the corrected `R`

* `descendedStabilizerAction_eq_deck` — the stabilizer action on `𝒞_p` **is**
  the order-two deck action read through the determinant character; this is the
  factorization hypothesis of [Va3, §3.4.5], proved, not assumed (via the new
  general lemma `ICMGeometry.extendGenericAction_congr`: the extension property
  extends equal generic automorphisms to equal integral ones).
* `descendedStabilizerAction_levelThree_eq_one`, `correctedStageOneQuotient` —
  stage one, `𝒞_p ⟶ 𝒞_p/K(3)`, is the identity.
* `va3TargetComponentCompactQuotientDataRCorrected` — the field `R`, whose
  projection is the order-two quotient transported by
  `FiniteLevelQuotient.ofFactorization`.  **It is not
  `quotientOfTrivialAction`.**
* `va3RCorrected_isQuotient` — the universal property against all scheme
  targets.
* `va3RCorrected_two_stage` — the exact relation
  `proj = stageOne.proj ≫ deckStage.proj`.
* `va3RCorrected_projection_proEtale` — pro-étale / finite-level compatibility
  (Deligne continuity) of the corrected projection.
* `deckStageQuotient_proj_not_isIso`, `va3RCorrected_proj_not_isIso` — the
  finite deck quotient, and the corrected compact-open projection, are **not**
  invertible.

The order-two quotient datum of the abstract `𝒞_p`, with its pro-étale
realization and smoothness/finite-type clauses, is Va3 6.2.3's own assertion
and is an explicit input; the corresponding object for the *concrete* integral
level-three model was constructed in Round 1.

## Part C — the corrected `P`

`va3FiniteAdelicMapCompatibilityPCorrected` uses the full homomorphism
`fullFiniteAdelicMap : G₂(𝔸_f) ⟶ G^{ad}(𝔸_f)`; nothing is restricted to the
toric factor.  The frozen field meaning is **not** silently changed: the ledger
now states explicitly that the requirement consumed downstream is

`image(H₀⁺) ≤ ambient finite level`

and not literal inclusion in the kernel.  Formalized:

* `fullFiniteAdelicMap_correctedCompactOpen_mem` — the containment, for the
  explicit level `correctedAdjointFiniteLevel = K^{ad}(3) ⊔ ⟨image δ⟩`;
* `correctedAdjointFiniteLevel_eq_sup_image` — that level is the adjoint
  principal level three enlarged by the image of `H₀⁺` and nothing more;
* `va3PCorrected_targetGeneric_equivariant` — generic equivariance;
* `va3PCorrected_compactOpen_invariant` — compatibility of the component map
  with the ambient finite-level target under `𝒽₀`.

## Part D — the corrected `G`

* `va3HCorrected_orbitComponent_subsingleton` — the Hecke-translate index is a
  subsingleton (the target generic Shimura variety is connected).
* `va3GCorrected_of_translate_isIso`, `va3GCorrected_of_isIso` — the field `G`,
  i.e. Va3 3.2.14 at the corrected compact level, from the generic
  identification of `𝒞_p/H₀⁺` with the selected component of the ambient
  adjoint model.  This is the preferred route
  `IsIso → IsOpenImmersion ∧ IsClosedImmersion`; both clauses are read off in
  `va3GCorrected_generic_isOpenImmersion` and
  `va3GCorrected_generic_isClosedImmersion`.

The single remaining input is the generic identification itself, which is a
statement about the abstract Mumford-descended component supplied by the
caller-given production input; the concrete counterpart (over `ℚ` the
corrected quotient *is* the degree-two cover-to-adjoint morphism onto the
adjoint object) was formalized in Round 1.  *(The identification of the
abstract component with the concrete level-three model is still not available
in the repository, so this input is not discharged here.)*

## Part E — the obstruction disappears

* `va3GCorrected_deck_invariant_after_quotient` — the deck automorphism becomes
  trivial after the `H₀⁺` quotient (it is coequalized by the projection);
* `va3GCorrected_generic_mono` — the resulting compact-level generic map is a
  monomorphism;
* `va3GCorrected_obstruction_hypothesis_fails` — the hypothesis
  `IsIso R.quotient.proj` of
  `isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` is **false**
  at the corrected level, for every field `R`;
* `va3GCorrected_not_isEmpty` — with the corrected generic identification the
  field `G` is inhabited, in explicit contrast with `va3GFull_isEmpty`.

The old obstruction theorem is retained only as the regression that principal
`K(3)` was the wrong compact open subgroup.

## Part F — full-carrier consistency

`RequestProject/Conditional/FiniteLevelTwoStageQuotient.lean` proves, from the
universal property alone,

* `IsFiniteLevelQuotient.transportIso` — transport of a finite-level quotient
  along an identification of models;
* `IsFiniteLevelQuotient.existsUnique_twoStage` — the universal property of a
  two-stage tower;
* `IsFiniteLevelQuotient.invariant_twoStage`.

`StandardModularVa3CorrectedFullCarrierBridge` applies them to the **full**
prime-to-`p` object `ModularPrimeToPICM`, whose own field `levels` supplies the
first stage and whose `levelThreeIso` identifies `𝓜/H^p(3)` with the concrete
level-three model:

* `levelThreeDeckAction`, `isFiniteLevelQuotient_levelThreeDeckStage` — the
  order-two deck quotient as the second stage of that tower;
* `fullCarrierCorrectedProj` — `𝓜 ⟶ 𝓜/H^p(3) ⟶ (𝓜/H^p(3))/(H₀⁺/K(3))`;
* `fullCarrierCorrectedProj_invariant`,
  `fullCarrierCorrectedProj_existsUnique` — its invariance and two-stage
  universal property.

No second tower is created: the first step is literally the one
`ModularPrimeToPICM` already encodes.  The standing hypothesis is
`IsUnit (2 : O_(v))`, the hypothesis under which Round 1 constructs the
integral deck quotient.

## Accounting

`va3SourceDataProducerCorrected`: **14 of the 17 fields of Va3 6.2.3 internal**
— the banked baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`; `K`, `Q`,
`SFF` (conditional on the narrow caller inputs `hproj`, `hsurj`); and the
corrected `H`, `R`, `P`, `G`.  Caller fields: `T`, `F`, `V`.  The old
principal-level producer `va3SourceDataProducerFullHecke` (13 of 17) is kept as
a regression and is not counted.

## Requested report items

1. **Exact ambient group**: `ModularCurveToricTarget.group.Points
   RationalFiniteAdeleRing`, i.e. `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`, with the
   represented finite-adelic evaluation topology.  Unchanged from the previous
   round; not restricted to any factor.
2. **Exact stabilizer**: the whole of `G₂(𝔸_f)` (`va3HCorrected_stabilizer`),
   because the selected component is the unique connected component at this
   level; this is the only use of the toric class-set computation, and it is
   *not* used to trivialize the action.
3. **Exact compact open**: `H₀⁺ = ⟨K(3), δ⟩ = K(3) ∪ δ·K(3)`
   (`StandardModularCorrectedCompactOpen.correctedCompactOpen`), compact and
   open, containing `K(3)` with `H₀⁺/K(3) ≃ ℤ/2`.
4. **Is corrected `R.proj` an isomorphism?**  No — provably not, for every
   field `R` over the corrected `H` (`va3RCorrected_proj_not_isIso`); likewise
   the finite deck stage (`deckStageQuotient_proj_not_isIso`).
5. **Generic degree before the quotient**: two.  The deck group acting is
   `H₀⁺/K(3)` with `Nat.card = 2`
   (`StandardModularCorrectedCompactOpen.correctedQuotient_card`), the cover is
   free of rank two over the deck invariants
   (`StandardModularIntegralDeckQuotient.deckBasis`), and over `ℚ` the
   projection is the degree-two cover-to-adjoint morphism, which is not an
   isomorphism (`correctedCompactQuotientProj_rat_not_isIso`).
6. **Generic degree after the quotient**: one — the corrected compact-level
   generic map is invertible onto the selected component, which is exactly the
   input `hU` of `va3GCorrected`; unconditionally it is a monomorphism once
   `G` is available (`va3GCorrected_generic_mono`).  The degree-two ambiguity
   has been removed by the quotient
   (`va3GCorrected_deck_invariant_after_quotient`).
7. **Proof status of `G`**: constructed at the corrected level from one source
   input — the generic identification of `𝒞_p/H₀⁺` with the selected component
   of the ambient adjoint model — and *not* refuted: the degree-two obstruction
   that made `G` impossible at `K(3)` provably does not apply here.  It is not
   unconditional: the identification of the abstract Mumford-descended
   component with the concrete integral level-three model is still missing from
   the repository.
8. **Updated source-field count**: **14 of 17** internal in
   `va3SourceDataProducerCorrected` (`T`, `F`, `V` remain caller fields); the
   old principal-level count of 13 is retired to regression status.

## Verification

| item | status |
| --- | --- |
| corrected `H`, `R`, `P`, `G` built individually | yes |
| full library build | `Build completed successfully` |
| `sorry` / `admit` / new axioms | none |
| axioms of all new endpoints | `propext`, `Classical.choice`, `Quot.sound` |
