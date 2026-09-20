# Round report — the corrected compact level as an actual finite-level quotient, and what is left of Va3 6.2.3's field `G`

Mathematical checkpoint 2026-09-17.  Everything below is machine-checked: each
new module builds, there is no `sorry`, and every new endpoint depends only on
`propext`, `Classical.choice`, `Quot.sound`.

## Starting position

The previous round proved that Va3 6.2.3's field `G` (Va3 3.2.14 at the
constructed compact level) is **impossible** whenever the compact-quotient
projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is invertible, i.e. at the production level
`𝒽₀ = K(3)`, which misses the order-two deck class of the cover-to-adjoint
quotient.  The corrected level `H₀⁺ = ⟨K(3), δ⟩` and the **integral** order-two
deck quotient of the level-three model had already been constructed
(`StandardModularCorrectedCompactOpen`, `StandardModularIntegralDeckInvolution`,
`StandardModularIntegralDeckQuotient`), but the two were not joined, and the
field `G` had no available route.

## Part A — the level action factorization (new, general)

`RequestProject/Conditional/FiniteLevelQuotientFactorization.lean`.

This is the formalization of the source sentence [Va3, §3.4.5] — "`𝓜/H₀` is the
quotient of `𝓜/H̃₀` by the finite group `H₀/H̃₀`" — as a transport principle for
the universal property of `VasiuICM.FiniteLevel.IsFiniteLevelQuotient`:

* `IsFiniteLevelQuotient.of_factorization`: if the action of a level `H ≤ Γ` on
  the model is the action of a group `Δ` read through a homomorphism
  `φ : Γ →* Δ`, and every element of `Δ` is realized by an element of `H`, then
  a quotient of the model by the whole of `Δ` *is* a quotient by `H`;
* `IsFiniteLevelQuotient.to_factorization`: the converse, so the two universal
  properties are literally the same property and nothing is lost in transport;
* `FiniteLevelQuotient.ofFactorization` and its `proj`/`structMor` lemmas: the
  packaged datum.

## Part B — the corrected level has an actual, nontrivial quotient

`RequestProject/Vasiu/StandardModularCorrectedCompactQuotient.lean`.

* `correctedAmbientDeckAction` — the actual action of the whole ambient
  finite-adelic group `G₂(𝔸_f)` on the **integral** level-three model, through
  the constructed level-three determinant character and the integral deck
  action.  It is the integral counterpart of the generic `fullTargetAction`.
* `correctedCompactOpen_deckCharacter_surjective` — `H₀⁺` realizes the whole
  deck group `H₀⁺/K(3) ≃ ℤ/2` (witness: the adelic deck lift `δ`).
* `isFiniteLevelQuotient_correctedCompactOpen`, `correctedCompactQuotient` —
  the integral deck quotient **is** an actual finite-level quotient of the
  level-three model by `H₀⁺`, with the full universal property against all
  scheme targets and no remaining boundary.  The universal property is inherited
  from the fpqc-torsor quotient of `StandardModularIntegralDeckQuotient` through
  Part A.
* `c_notMem_invariantSubalgebra` — the corrected level genuinely acts: the
  coordinate `C` is not a deck invariant over any base in which `2` is
  invertible.
* `correctedCompactQuotientProj_rat_not_isIso`,
  `correctedCompactQuotient_rat_proj_not_isIso` — over `ℚ` the projection is the
  already formalized degree-two cover-to-adjoint morphism, which is not an
  isomorphism.  This is precisely the opposite of the old level, whose quotient
  projection is the identity.

So the *mandatory* construction identified by the previous round — the integral
quotient of `𝒞_p` by the order-two deck action, as a finite-level quotient by an
actual compact open subgroup — now exists.

## Part C — what remains of the field `G`

`RequestProject/Conditional/Va3CompactLevelSingletonEmbedding.lean` and
`RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingSingleton.lean`.

* `isIso_sigma_ι_const_of_subsingleton` — for a constant coproduct over a
  subsingleton index every injection is an isomorphism.
* `subsingleton_orbitComponent_of_connected` — the Hecke-translate index set of
  Va3 6.2.3 is a subsingleton whenever the target generic Shimura variety is
  connected; this is the ambient-group-free form of the modular
  `va3H_orbitComponent_subsingleton`.
* `isIso_genericFibreMap_componentInducedCompactQuotientToAmbient` — with a
  subsingleton translate index, invertibility of the generic fibre of **one**
  translated compact-level map gives it for the assembled coproduct map.
* `va3CompactLevelGenericClosedEmbedding_of_translate_isIso` — hence the field
  `G` itself, from that single input.
* At the modular index: `va3HFullDeck_orbitComponent_subsingleton` and
  `va3GFullDeck_of_translate_isIso`.

Combined with the previous round's obstruction, the position on `G` is now
exactly:

| level | compact-quotient projection | field `G` |
| --- | --- | --- |
| `𝒽₀ = K(3)` | identity (`va3RFull_proj_isIso_of_chi_trivial`) | provably `IsEmpty` (`va3GFull_isEmpty`) |
| `𝒽₀ = H₀⁺ = ⟨K(3), δ⟩` | genuinely non-invertible (Part B, over `ℚ` the degree-two quotient) | reduced to one invertibility statement (Part C) |

## Part D — the corrected quotient satisfies the continuity clause

`RequestProject/Vasiu/StandardModularCorrectedQuotientEtale.lean`.

Over any noetherian base in which `2` is invertible:

* `finiteType_coordinateRing` — the level-three coordinate ring is of finite
  type over the base;
* `finiteType_invariantSubalgebra` — by the Artin–Tate lemma the deck invariants
  are of finite type over the base, hence a noetherian ring
  (`isNoetherianRing_invariantSubalgebra`);
* `finitePresentation_deck` — hence the cover is of finite presentation over the
  invariants, which was the one hypothesis the repository's finite-étale torsor
  theorem still carried;
* `etale_deckQuotientProj`, `isFinite_and_etale_deckQuotientProj` — the
  projection is finite étale;
* `isVasiuProEtaleCover_deckQuotientProj` (and
  `isVasiuProEtaleCover_deckQuotientProj_rat`) — it is therefore a Vasiu
  pro-étale cover, i.e. the Deligne-continuity clause of Va3 6.2.3 holds at the
  corrected level.

## Not achieved

The single remaining input of Part C — invertibility of the generic fibre of the
translated compact-level morphism at the corrected level — is **not** supplied
here.  Supplying it requires identifying the abstract Mumford-descended
component of `ActualModularProductionInput` with the concrete integral
level-three model of Part B; the production input is still entirely
caller-supplied, so that identification is not available in the repository
today.  The fields `T`, `F`, `V` were deliberately not re-banked: their only
derivations run through `IsIso R.proj`, which the corrected level refutes, and
`V` is indexed by a field `G`.

## Verification

| item | status |
| --- | --- |
| `H₀⁺` finite-level quotient of the integral level-three model | **theorem**, with the full universal property |
| that quotient's projection | genuinely non-invertible over `ℚ` |
| `Va3 §3.4.5` transport principle | **theorem**, both directions |
| corrected quotient projection finite étale / pro-étale cover | **theorem** (Part D) |
| field `G` at a subsingleton translate index | **reduced** to one invertibility input |
| that input at the modular index | not supplied (abstract vs concrete component) |
| axioms of all new endpoints | `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` / custom axioms | none |
