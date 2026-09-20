# Round report: Va3 6.2.3's field `G` on the corrected compact quotient

This round asked for Va3 3.2.14 (the field `G`) at the **corrected** compact
quotient — the one built in the previous round over the actual prime-to-`p`
Hecke group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`, its actual compact open subgroup
`𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp 3`, and the actual
finite-adelic map (`H`, `R`, `P` of `StandardModularVa3FullHeckeStabilizer`,
`StandardModularVa3FullCompactQuotient`, `StandardModularVa3FullFiniteAdelicMap`).

**Outcome: `G` does not hold on that quotient, and the mismatch is now a
machine-checked theorem rather than a narrative.**  Following the instruction
for that case, work stopped at the diagnosis: `G` was *not* weakened, no new
source assumption was introduced, and `T`, `F`, `V` were not re-banked.

Everything below builds (8427 jobs, no `sorry`), and every new endpoint depends
only on `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Part A — the compact-level generic map, and why it is not an immersion

New module `RequestProject/Conditional/Va3CompactLevelEmbeddingObstruction.lean`
works with the constructed compact-level map itself, i.e. with

```text
Q.componentInducedCompactQuotientToAmbient I A K H R P hrestrict
  : ∐_U 𝒞_p/𝒽₀  ⟶  𝓜 over O_(v₂),
```

whose generic fibre is exactly what the field `G` constrains.  Three facts
already in the repository do all the work:

* `componentInducedCompactQuotient_factorization` — the assembled map is the
  compact-quotient projection followed by that morphism;
* `componentInducedTargetGenericIso` (and `…_over`, `…_toAmbient`) — the
  generic fibre of `∐_U 𝒞_p` **is** the whole target generic Shimura variety,
  and its composite to `𝓜` is the actual generic comparison
  `targetGenericToBaseChange`;
* `componentInducedCompactQuotientProjection_isIso` — when `𝒽₀` acts trivially
  on `𝒞_p`, the assembled projection is invertible.

Hence, **whenever `R.proj` is invertible**, an open immersion at the compact
level is a monomorphism through which the entire generic comparison factors:

* `va3CompactLevelGenericClosedEmbedding_deckAut_eq_id` — the field `G` forces
  every automorphism `σ` of the target generic Shimura variety over the reflex
  field with `σ ≫ targetGenericToBaseChange = targetGenericToBaseChange` to be
  the identity;
* `Va3FiniteAdelicMapCompatibility.ambientAction_targetGenericToBaseChange_invariant`
  — the field `P` produces such automorphisms: any ambient Hecke element whose
  image acts trivially on the generic fibre of `𝓜` coequalizes the comparison
  (this is the general form of the compact-kernel invariance that `P` already
  supplied for `𝒽₀`);
* `isEmpty_va3CompactLevelGenericClosedEmbedding_of_ambient_deck` — therefore,
  if some ambient element acts **nontrivially** on the target generic Shimura
  variety but **trivially** on the ambient generic model, the field `G` is
  `IsEmpty`.

At the actual modular index
(`RequestProject/Vasiu/StandardModularVa3FullGenericEmbeddingObstruction.lean`):

* `va3GFull_isEmpty_of_deck` — for the rebuilt `H`, **every** field `R` with
  invertible projection and **every** field `P` admits no field `G`, as soon as
  there is an element `g` with `χ g ≠ 1` (so it acts by the deck involution of
  the degree-two cover-to-adjoint quotient of Va3 §3.2.7(2)) whose image acts
  trivially on the generic fibre of the ambient model (i.e. the ambient model
  is the adjoint model containing that deck class);
* `va3GFull_isEmpty` — the same for the constructed `va3RFull`, whose
  projection is the identity because `χ` is trivial on the principal
  level-three subgroup (`hchi`).

**The precise mismatch.**  The compact-open quotient was supposed to remove the
deck action that makes the generic comparison degree two.  At the production
level it removes nothing: the deck class is the element by which the adjoint
level is *larger* than the image of the cover level, and it is not in the
principal level-three subgroup `𝒽₀`.  So after quotienting, the compact-level
generic map is still the degree-two comparison, which coequalizes a
non-identity automorphism and hence is not even a monomorphism — a fortiori
not an open immersion.

**What would fix it, stated formally.**
`va3CompactLevelGenericClosedEmbedding_of_isIso` reduces `G` to a single
isomorphism statement (generic fibre of the compact-level morphism invertible),
which is the source's own route through the identification with an
open-and-closed part of the ambient variety.  Combined with the obstruction,
such an isomorphism can exist only for a compact open subgroup containing the
deck class — and there, by
`StandardModularVa3QuotientNontriviality.va3RFull_proj_not_isIso_of_chi`, the
projection `𝒞_p ⟶ 𝒞_p/𝒽₀` is provably **not** invertible.  Building the field
`R` at such a level requires the *integral* quotient of `𝒞_p` by the order-two
deck action; the repository has the quotient universal property only for affine
targets of the *generic* object (`adjoint_universal_property_affine`).  That
construction is the next concrete task, unchanged from the previous round's
assessment but now with a proof that it is not optional.

## 2. Parts B, C, D — not attempted, by instruction

The brief was explicit: re-evaluate `T`, `F` and derive `V` only after `G`
succeeds, and do not weaken `G` if it fails.  `G` fails on the corrected
quotient, so:

* field `T` was **not** re-banked.  The only derivation available at this index
  is still `Va3CompactQuotientExtensionPropertyDescent_of_isIso`, and it applies
  precisely in the branch (`χ` trivial on `𝒽₀`) in which `G` is now proved
  impossible; banking it would bank a branch that cannot complete Va3 6.2.3;
* field `F` was **not** re-banked, for the same reason;
* field `V` was **not** derived: its statement is indexed by a field `G`, which
  does not exist in this branch.

`va3SourceDataProducerFullHecke` therefore still supplies 13 of the 17 fields
(`E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`, the conditional `K`, `Q`, `SFF`,
and the rebuilt `H`, `R`, `P`), with `T`, `F`, `G`, `V` caller fields.  The
source count is unchanged at **13 of 17**; this round added no field and
removed none.

## 3. Part E — transfer nontriviality

* `not_hasNontrivialTransfer` (in `StandardModularActualProductionIndex`) is
  and remains a statement about `va3SourceDataProducerFull`, i.e. about the
  **rejected** toric-only specialization; its docstring already labels it a
  regression.  It is not part of the production conclusion cone.
* For the **corrected** quotient the question is now settled in both
  directions:
  * `va3FullHecke_not_hasNontrivialTransfer` — at the actual production level
    (`𝒽₀` = principal level three, on which `χ` is trivial) any package
    assembled by `va3SourceDataProducerFullHecke` has an **invertible**
    target-normalization projection, so `HasNontrivialTransfer` is **refuted**;
  * `va3FullHecke_transfer_not_isIso_of_chi` — if the compact open subgroup
    does meet a nontrivial determinant class, then for **every** field `R` over
    the rebuilt `H` the target-normalization projection is not invertible, i.e.
    the transfer *is* nontrivial.  This rests on the new general theorem
    `targetNormalizationCompactQuotientProjection_not_isIso`, itself proved
    from `isIso_proj_of_componentInducedCompactQuotientProjection_isIso` (the
    converse of `componentInducedCompactQuotientProjection_isIso`: the
    assembled projection is invertible only if the single compact-quotient
    projection is).

So the answer to "is the modular example too trivial, or must another
production level be chosen?" is: **the level is too small, and the two
requirements coincide.**  Both the anti-vacuity condition and Va3 3.2.14 need a
compact open subgroup that contains the deck class; the principal level-three
subgroup does not.

## 4. Verification

| item | status |
| --- | --- |
| does `G` hold on the corrected quotient? | **No** — `va3GFull_isEmpty_of_deck`, `va3GFull_isEmpty`: it is `IsEmpty` whenever `R.proj` is invertible and a deck class with trivial ambient action exists |
| is the corrected `R.proj` nontrivial? | Not at this level: it is the identity (`va3RFull_proj_isIso_of_chi_trivial`), because `χ` is trivial on the principal level-three subgroup.  It is provably non-invertible exactly when `𝒽₀` meets a nontrivial determinant class (`va3RFull_proj_not_isIso_of_chi`) |
| does `T` use actual descent or `IsIso`? | Neither: `T` is **not** banked this round; it remains a caller field |
| does `F` use actual integrality? | `F` is **not** banked this round; it remains a caller field |
| is `V` derived? | No: `V` is indexed by `G`, which is impossible in this branch |
| `HasNontrivialTransfer` | refuted at the production level; proved to hold in the branch where `𝒽₀` meets a nontrivial determinant class |
| source count | **13 of 17** (`E`, `C`, `I`, `A`, `hrestrict`, `N`, `hp2`, `K`, `Q`, `SFF`, `H`, `R`, `P`); `T`, `F`, `G`, `V` caller |
| axioms of all new endpoints | `propext`, `Classical.choice`, `Quot.sound` |
| build | full project builds, no `sorry`, no new axiom |
