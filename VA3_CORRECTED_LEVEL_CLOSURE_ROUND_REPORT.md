# Round report — the corrected compact level: transfer nontriviality, the M1 witness, and the quotient clauses

Mathematical checkpoint 2026-09-18.  Everything stated below as a theorem is
machine-checked: each new module builds, there is no `sorry`, and every new
endpoint depends only on `propext`, `Classical.choice`, `Quot.sound`.
Everything not formalized is marked explicitly.

## Starting position

The checked-out tree already contained the deck-torsor round: at the corrected
compact open subgroup `H₀⁺ = ⟨K(3), δ⟩` the descended cover morphism
`ν : 𝒞_p ⟶ 𝓜_{O_(v₂)}` is a global fpqc `ℤ/2`-torsor
(`deckTorsorCovering`, `isFiniteLevelQuotient_descendedCoverMorphism_unconditional`),
so all seventeen fields of `Va3Lemma623SourceData` are internal
(`va3SourceDataProducerCorrectedFinal`).  What that package had *not* yet been
used for, and what this round supplies, is the downstream consumer of Va3 6.2.3
and a reduction of the remaining caller bundle.

## New modules

| module | content |
| --- | --- |
| `RequestProject/Vasiu/StandardModularVa3HonestM1Corrected.lean` | nontriviality of the assembled transfer; the honest M1 witness at the corrected level |
| `RequestProject/Foundations/QuasiCompactRightCancel.lean` | quasi-compactness descends along a surjection of sources |
| `RequestProject/Vasiu/StandardModularVa3DeckQuotientDerived.lean` | Va3 6.2.3's five clauses about `𝒞_p/𝒽₀` as theorems; the reduced caller bundle |
| `RequestProject/Concrete/AffineGroupPointsTopologicalGroup.lean` | points of an affine group over a topological ring form a topological group; total disconnectedness |
| `RequestProject/Vasiu/StandardModularAdelicTopologicalGroup.lean` | [Va3, §2.1] for `𝔾ₘ(𝔸_f)` and for `G₂(𝔸_f)` |
| `RequestProject/Foundations/FiniteAdeleTotallyDisconnected.lean` | the finite adele ring is totally disconnected |
| `RequestProject/Vasiu/StandardModularVa3RedundantWiringClauses.lean` | the wiring clauses `htop`, `htd` and `hft` are theorems |

## 1. The transfer of the corrected package is nontrivial

`hasNontrivialTransfer_va3SourceDataProducerCorrectedFinal`.  At the corrected
level the compact-quotient projection is provably not invertible
(`va3RCorrected_proj_not_isIso`: the deck class acts nontrivially on `𝒞_p`), so
by `targetNormalizationCompactQuotientProjection_not_isIso` the assembled
projection of the target normalization onto the compact level is not invertible
either.  That is exactly the anti-vacuity clause `HasNontrivialTransfer`.  It is
the precise opposite of the retained regression `not_hasNontrivialTransfer`,
which records that the rejected toric-only specialization of `H`, `R`, `P`
collapses the quotient.

## 2. The honest M1 witness at the corrected level

`honestM1WitnessCorrectedFinal`: the only argument left, besides the caller
wiring bundles, is nonconstancy of the base compact-open tower.  Compare
`honestM1WitnessFull`, whose arguments still included the fields `G`, `V` and
the nontriviality of the transfer.

## 3. Va3 6.2.3's clauses about `𝒞_p/𝒽₀` are theorems

The bundle `Va3CorrectedHeckeInputs` carried five clauses which the source
asserts about the quotient: the order-two quotient datum, its Deligne
continuity, its smoothness, its local finite type and its quasi-compactness.
All five are now proved at this index:

* `descendedCoverMorphism_deck_invariant` — `ν` is invariant under the deck
  action, since that action is the stabilizer action read through the
  level-three determinant character;
* `deckGraphsCover`, `isGlobalFpqcTorsor_descendedCoverMorphism_deck`,
  `isFiniteLevelQuotient_descendedCoverMorphism_deck`, `deckQuotientDerived` —
  the two graph sections of the deck action cover the fibre square, so `ν` is a
  global fpqc `ℤ/2`-torsor and the ambient adjoint model *is* `𝒞_p/𝒽₀`, with
  the universal property against all scheme targets;
* `deckQuotientDerived_smooth`, `deckQuotientDerived_locallyOfFiniteType` — the
  structure morphism of the quotient is that of the ambient model, which is
  smooth, hence locally of finite type;
* `deckQuotientDerived_quasiCompact` — via the new general lemma
  `VasiuICM.quasiCompact_of_surjective_comp`: if `f ≫ g` is quasi-compact and
  `f` is surjective, then `g` is quasi-compact.

`Va3CorrectedHeckeCore` is the resulting reduced caller bundle, and
`Va3CorrectedHeckeCore.toInputs` produces the full one;
`honestM1WitnessCorrectedCore` is the M1 witness fed by it.

## 4. [Va3, §2.1] as a theorem, in the topological-group half

`AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology`: for a
commutative topological ring `A`, the `A`-points of an affine group form a
topological group for the coordinate-evaluation topology.  Multiplication is
convolution against the comultiplication, so for each coordinate `x` the map
`(f, g) ↦ (f * g) x` is a finite sum of products `f a · g b`; continuity follows
by induction on the tensor `Δ x`.  Inversion is a single coordinate evaluation
at the antipode.  Instantiated at the two ambient groups of the modular index
(`toricIdeleGroup_isTopologicalGroup`, `fullAmbientGroup_isTopologicalGroup`),
this removes the topological-group input from the reduced bundle and from the
wiring bundle (`va3WiringInputs_htop`).

`totallyDisconnectedSpace_evaluationTopology` reduces the total-disconnectedness
clause to the same property of the coefficient ring: the points are a subspace
of a product of copies of `A`.  That property is proved too, in
`RequestProject/Foundations/FiniteAdeleTotallyDisconnected.lean`: a valuation
topology is nonarchimedean (`nonarchimedeanAddGroup_of_valued`), hence a
Hausdorff valued ring is totally separated and totally disconnected
(`totallyDisconnectedSpace_of_valued`), and the finite adele ring injects
continuously into the product of the adic completions
(`totallyDisconnectedSpace_finiteAdeleRing`).  So both
`toricIdeleGroup_totallyDisconnected` and `fullAmbientGroup_totallyDisconnected`
are theorems, and only local compactness of [Va3, §2.1] remains an input.

## 5. Redundant wiring clauses

`va3WiringInputs_htop`, `va3WiringInputs_htd` and
`descendedComponent_locallyOfFiniteType`: the clauses `htop`, `htd` and `hft` of
the modular wiring bundle are theorems, the last one because the
Mumford-descended component is already known to be smooth over the target reflex
ring.

## Not achieved

* **Local compactness of the ambient finite-adelic groups.**  Pinned Mathlib has
  no `LocallyCompactSpace` instance for `IsDedekindDomain.FiniteAdeleRing ℤ ℚ`,
  and in any case local compactness of the point groups would need the
  coordinate-evaluation topology of a finite-type Hopf algebra to be identified
  with the topology of a closed subspace of a finite power of the coefficient
  ring.  This is the only clause of [Va3, §2.1] still assumed.
* **The remaining wiring inputs** `hproj` (the `𝓜`-coordinate naturality
  equation of the field `K`), `hqc`, `baseAction`, `hsurj`, and the clauses
  `hbaseLevel`, `hequiv` of the reduced bundle.
* **Nonconstancy of the base compact-open tower**, and the production input
  `ActualModularProductionInput` itself.

## Verification

| item | status |
| --- | --- |
| seven new modules built individually | yes |
| whole library `lake build` | succeeds |
| `sorry` / `admit` / new axioms | none |
| axioms of all new endpoints | `propext`, `Classical.choice`, `Quot.sound` |
