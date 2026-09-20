# Round report — Va3 Lemma 6.2.3's field `V` (Remark 3.2.15) is a theorem

Mathematical checkpoint 2026-09-17 (later round).  Everything below stated as a
theorem is machine-checked: each new module builds, there is no `sorry`, and
every new endpoint depends only on `propext`, `Classical.choice`, `Quot.sound`.
Everything not formalized is marked explicitly.

## Starting position

The previous round had banked fourteen of the seventeen fields of
`Va3Lemma623SourceData` at the corrected compact open subgroup
`H₀⁺ = ⟨K(3), δ⟩` (`va3SourceDataProducerCorrected`), leaving `T`, `F`, `V` as
caller fields.  `V` — Va3 Remark 3.2.15 at the constructed compact level — had
never been derived at any index; only an alternative route through a
caller-supplied strict-henselian component comparison existed
(`componentInducedCompactQuotientToAmbient_isOpenImmersion`), which needs the
extra datum `Va3StrictHenselianCompactQuotientComponentComparison`.

## New modules

| module | content |
| --- | --- |
| `RequestProject/Conditional/Va3Remark3215FromExtensionProperty.lean` | Remark 3.2.15 as a general theorem about integral canonical models |
| `RequestProject/Conditional/Va3Remark3215CompactLevelDerived.lean` | the field `V` of Va3 6.2.3, derived at every index |
| `RequestProject/Conditional/Va3CompactQuotientRealizationIndependence.lean` | `T` and `F` depend only on the compact open level |

## The general theorem

`ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen` and
`isClosedImmersion_of_generic_clopen`.  Let `φ : M_c ⟶ M_a` satisfy
`φ ≫ f_a = f_c`, let its generic fibre `φ_K` be an open **and** a closed
immersion, and assume

* `N` — Va3's normal-flat generic-clopen extension theorem for the test class
  (already the field `N` of Va3 6.2.3);
* density of the generic fibre of every healthy regular test scheme (already
  proved in the repository from the source extension data `A`);
* `HasExtensionProperty T f_c`, `HasExtensionProperty T f_a`, with both
  structure morphisms healthy regular — i.e. both models are integral canonical
  models.

Then `φ` is an open immersion and a closed immersion.

The proof is Vasiu's argument, carried out in full:

1. `φ_K` being a closed immersion, its image has an open complement, so the
   ambient generic fibre is the disjoint union `M_{c,K} ⊔ Z`
   (`instIsIsoPiecesDesc`, by `isOpenImmersion_sigmaDesc` plus surjectivity).
2. `N`, applied to the ambient model with that two-piece generic splitting,
   returns disjoint opens `U ⊔ U' = M_a` whose generic parts respect the
   splitting.  With a two-element index set `U` is *closed*, being the
   complement of `U'`.
3. A point of a generic fibre lifts through a morphism of models whenever its
   image does (`mem_range_genericFibreMap_of_mem_range`, from the fact that the
   generic fibre square is a pullback square of schemes and the underlying set of
   a scheme-theoretic pullback surjects onto the set-theoretic fibre product).
   Hence the generic image of `φ` meets `U'` nowhere, so it lands in `U`.
4. Density of the generic fibre of `M_c` and closedness of `U` upgrade this to
   `range φ ⊆ U`, so `φ` factors as `L ≫ U.ι`.
5. The extension property of `f_c` applied to the healthy regular test scheme
   `U` produces `ψ : U ⟶ M_c` with generic fibre the comparison morphism of
   `N`; the uniqueness halves of the extension properties of `f_c` and of `f_a`
   give `L ≫ ψ = 𝟙` and `ψ ≫ L = 𝟙`.
6. So `φ = L ≫ U.ι` with `L` invertible and `U.ι` an open and closed immersion.

## The field `V`

`Va3EffectiveGaloisComponentDescent.va3Remark3215CompactLevelOpenClosed_of_icm`
instantiates the general theorem at the compact-level morphism
`𝒞_p/𝒽₀ ⟶ 𝓜_{O_(v₂)}` of Va3 6.2.3:

* the generic clopen immersion is the field `G`;
* the two integral canonical models are the witnesses that already index the
  field `V` itself (`componentInducedCompactQuotientModel_isICM`,
  `ambientModel_isICM`);
* `N` is the banked field `N`, and density comes from `A`.

No new source input is consumed, so `V` is a theorem at **every** index, not
only at the corrected compact level.

## Accounting

`va3SourceDataProducerCorrectedWithV`
(`RequestProject/Vasiu/StandardModularVa3CorrectedProducer.lean`) supplies
**fifteen of the seventeen** fields of Va3 6.2.3 internally: the banked
baseline `E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`; `K`, `Q`, `SFF`
(conditional on the two narrow caller inputs of `Va3WiringInputs`); the
corrected `H`, `R`, `P`, `G`; and now `V`.  Caller fields: `T` and `F` only.

## Not achieved

* **`T`** ([Va3, 3.2.3.1 6)]): descent of the extension property through the
  compact-quotient projection.  The obstruction is precise: for a healthy
  regular test scheme `Y` and a generic morphism `Y_K ⟶ (𝒞_p/𝒽₀)_K`, descending
  requires extending the induced deck torsor over `Y_K` across the special
  fibre, and the complement of `Y_K` in `Y` has codimension one, so purity does
  not apply.  No route through pinned Mathlib is available.
* **`F`** ([Va3, 2.9, 3.2.2 1)]): integrality of the compact-quotient
  projection.  By `va3CompactQuotientProFinite_of_comparison` this depends only
  on the level, so it would follow from integrality of the *concrete* integral
  deck quotient (`isFinite_deckQuotientProj`, already proved) once the abstract
  Mumford-descended component is identified **integrally** with the concrete
  level-three model.  Only the generic identification is available so far
  (`isQuotientBy_genericFibreMap_descendedToAmbient`).

## Verification

| item | status |
| --- | --- |
| three new modules built individually | yes |
| whole library `lake build` | succeeds |
| `sorry` / `admit` / new axioms | none |
| axioms of all new endpoints | `propext`, `Classical.choice`, `Quot.sound` |
