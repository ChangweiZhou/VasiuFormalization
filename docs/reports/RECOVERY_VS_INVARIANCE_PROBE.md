# Recovery versus invariance — audit probe

Round R2, Prompt 4.  **Audit only.**  No endpoint was touched; the only code
added is `RequestProject/Open/RecoveryVsInvariance.lean`, three unproved
`Prop`-valued statements.

The question: does any chain in this repository *derive* the **recovery
equality** — the stabilizer of the admissible tensor family **equals** the
target Lie algebra / group — from facts that are themselves proved, or is
recovery assumed at every occurrence?

Throughout, *invariance* means the inclusion `target ≤ stabilizer` ("the target
fixes the tensors") and *recovery* means the equality
`stabilizer = target` (equivalently the reverse inclusion
`stabilizer ≤ target`, "the tensors have no extra symmetries").

Source: `sources/Va3_src/Va3_2003.tex`, i.e. `PC` = A. Vasiu, *Integral
Canonical Models of Shimura Varieties of Preabelian Type* (math/0307098).  All
quotations below are from that file, with line numbers.  Moonen's paper is
**not** in this repository, so no claim in this report is attributed to Moonen's
text.

## 1. Occurrence table

| # | occurrence | file:line | status | derived from / consumed by |
| --- | --- | --- | --- | --- |
| 1 | `TwoTierHodgeTensorData.admissibleLieRecovery` (`admissibleFamily.infinitesimalStabilizerLie A = targetLie`) | `Conditional/TwoTierMixedTensorFamily.lean:94` | **FIELD** | supplied by the caller; consumed by #2 and #9 |
| 2 | `TwoTierHodgeTensorData.locusLieRecovery` | `…:118` | **DERIVED** | from #1 and `extraTensorInvariant`, via `infinitesimalStabilizerLie_sum` and `inf_eq_left` |
| 3 | `TwoTierHodgeTensorData.locusLieRecovery_toSubmodule` | `…:128` | **DERIVED** | `congrArg` on #2 |
| 4 | `TwoTierHodgeTensorData.mem_locusStabilizer_iff_mem_targetLie` and its converse | `…:136,148` | **DERIVED** | from #3 |
| 5 | `TwoTierHodgeTensorData.ofExplicitDegreeFourAdmissible`, argument `hrecover` | `…:176,189` | **FIELD** (hypothesis of the constructor) | the explicit degree-four projector/Killing/toric family is *not* proved to recover the target; recovery is an input of the constructor |
| 6 | `SeparatedHodgeTensorData.locusNoExtraInfinitesimalSymmetries` (`(admissible.sum extra).infinitesimalStabilizerLie A ≤ targetLie`) | `Conditional/SeparatedHodgeTensorData.lean:41` | **FIELD** | the recovery half, supplied; consumed by #7 |
| 7 | `SeparatedHodgeTensorData.locusLieRecovery` | `…:71` | **DERIVED** | `le_antisymm` of #6 and `targetLie_le_locusStabilizerLie` (itself derived from the two invariance fields) |
| 8 | `SeparatedHodgeTensorData.locusLieRecovery_toSubmodule`, `mem_locusStabilizer_iff_mem_targetLie`, `mem_targetLie_iff_mem_locusStabilizer` | `…:79,86,95` | **DERIVED** | from #7 |
| 9 | `SeparatedHodgeTensorData.ofStrongTwoTier.locusNoExtraInfinitesimalSymmetries := D.locusLieRecovery.le` | `…:136` | **DERIVED** (from #2, hence ultimately from FIELD #1) | conversion of the strong package |
| 10 | `ofStrongTwoTier_locusLieRecovery` | `…:141` | **DERIVED** | #7 applied to #9 |
| 11 | `admissible_invariance_does_not_force_recovery` | `…:150` | **PROVED** (a counterexample, not a recovery) | records that `≤` does not give `=` |
| 12 | `HodgeSeparatedTensorComparison`: `hLie := C.tensorData.locusLieRecovery_toSubmodule`; `toHodgeMixedTensorActionComparison_tensorLie_eq_targetLie` | `Conditional/HodgeSeparatedTensorComparison.lean:119,157` | **DERIVED** (consumer) | transports the slice/tangent package along #8 |
| 13 | `HodgeTwoTierTensorComparison`, same two uses | `Conditional/HodgeTwoTierTensorComparison.lean:121,159` | **DERIVED** (consumer) | via #3 |
| 14 | `Tensors.AdmissibleAtP` clause `IntegrallyReductiveOverZp` | `RequestProject/Tensors.lean:43` | **OPEN** (abstract `Prop`) | no recovery content; intended meaning is `PC` (4.3.5) — see §3 |
| 15 | `Tensors.AdmissibleAtP` clause `SelfDualLattice` | `…:43` | **OPEN** (abstract `Prop`) | perfectness of `ψ` on the lattice; no recovery content |
| 16 | `Tensors.AdmissibleAtP` clause `degree ≤ 2*(p-2)` | `…:43` | **PROVED where used** | `degree_four_le_bound` is a genuine arithmetic theorem |
| 17 | `Tensors.LieRecovery` | `…:64` | **OPEN** (named implication) | `PC` 4.3.10(b); its conclusion is *integral reductivity*, **not** a stabilizer equality |
| 18 | `Tensors.admissible_for_hodge` | `…:111` | **PROVED**, but assumes `IntegrallyReductiveDerived`, `IntegrallyReductiveToric`, `SelfDualLattice` and the combination step as hypotheses | contains no recovery equality at all |

**No occurrence of the recovery equality anywhere in the tree is derived from
proved facts.**  Every derivation (#2, #7, #9, #10, and the consumers #12, #13)
bottoms out in one of the two supplied fields #1 or #6 — or, for #5, in a
constructor hypothesis.  The only proved statement in the vicinity, #11, points
the other way: invariance does not force recovery.

## 2. Answer to the probe question

> Does any chain derive the recovery equality from facts that are themselves
> proved?

**No.**  Recovery is assumed at every occurrence, in exactly two places:

* `TwoTierHodgeTensorData.admissibleLieRecovery` — the *strong* case, where the
  admissible family alone recovers the target;
* `SeparatedHodgeTensorData.locusNoExtraInfinitesimalSymmetries` — the
  source-faithful case, where only the *full* family (admissible plus extra
  locus tensors) is required to have no extra infinitesimal symmetries.

Everything else is bookkeeping around these two.

**Shortest hypothetical chain that would derive it.**  Two steps, both stated in
`RequestProject/Open/RecoveryVsInvariance.lean`:

1. `OpenRecovery.deligne_tensor_stabilizer_recovery` — in characteristic zero a
   reductive subgroup of `GL(W)` is the exact stabilizer of a *finite* family of
   tensors.  This is what supplies the extra locus tensors, and it is what `PC`
   invokes (see §4).
2. `OpenRecovery.lie_recovery_of_group_recovery` — the group-level stabilizer
   equality differentiates to the Lie-level equality
   `family.infinitesimalStabilizerLie A ≤ target` used by
   `locusNoExtraInfinitesimalSymmetries`.

Step 1 is the mathematical content; step 2 is the change of level (group to Lie
algebra), which is standard in characteristic zero but is not formalized here
because the group-level notion does not exist in the abstract scaffold layer.
With both, #6 becomes a theorem and #1 remains — correctly — a strictly stronger
optional hypothesis.

## 3. The represented layer and `Tensors.AdmissibleAtP`

`Tensors.AdmissibleAtP p IntegrallyReductiveOverZp SelfDualLattice degree` is a
plain conjunction of two abstract `Prop`s and an arithmetic inequality.  Its
first clause is intended to mean `PC` (4.3.5), quoted in §4.  The represented
layer (`Concrete/`, `Conditional/AE3*`) works with actual `AffineGroupHopf`
objects and, since this round, with an actual definition of reductivity
(`AffineGroupHopf.IsReductive`).

**Verdict: the two are not joined, and one step is missing.**  The missing step
is not the recovery equality — it is the *universal quantification* of (4.3.5).
The represented layer proves reductive-closure statements about particular
bases; (4.3.5) quantifies over **every** faithfully flat integral (resp.
reduced) `ℤ_(p)`-algebra `R` and **every** enveloping free `R`-module `M`.  That
statement is now recorded, in terms of the actual predicate, as
`OpenRecovery.wellPositioned_representedForm`, classified `OPEN`.

Note also that joining the layers as the source joins them (`PC` §§4.3.10(b),
4.3.13, 3.1.6 → 5.7.1) would *not* produce a recovery equality: as §4 shows,
none of those results asserts one.

## 4. (a)/(b)/(c) classification, with source quotations

The verdict is **(b)**: recovery requires an input the source supplies and we
have not yet formalized.  This is the expected outcome and is **not** a gap in
Vasiu.  The evidence is four passages.

**(i) `PC` §4.3.4, definition of a well positioned family (lines 2780–2793).**
The definition contains no stabilizer clause at all:

> "The family of tensors `(s_α)_{α∈𝒥}` is said to be `O`-well positioned with
> respect to `ψ` for the group `H` if the following condition is satisfied:
> (4.3.5) For any faithfully flat integral ring `R` over `O` and for any free
> `R`-module `M`, satisfying `M[1/π] = W ⊗_K R[1/π]` and enveloping the family
> of tensors `(s_α)_{α∈𝒥}` with respect to `ψ`, the Zariski closure of
> `H_{R[1/π]}` in `GSp(M,ψ)` is a reductive group scheme `H_R` over `R`."

**(ii) `PC` §4.3.6 2) — the stabilizer clause was deliberately dropped
(line 2888).**

> "The definition of `O`-well positioned families of tensors presented here is
> different from the one in [Va1, 3.7.4], where we also asked that the subgroup
> of `GSp(M,ψ)` fixing `v_α`, `∀α ∈ 𝒥`, is a group scheme whose connected
> components of the origins of its fibres are (reductive groups defined by) the
> fibres of `H_R`."

So the recovery equality is not part of the admissibility notion in `PC`; the
formalization's separation of `admissibleTensorInvariant` (`≤`) from the
recovery half is *faithful* to the source, not a defect.

**(iii) `PC` §5.1, condition (∗) (lines 3263–3267).**  Condition (∗) is
likewise about well-positionedness and degree, with no stabilizer equality:

> "(∗) There is an injective map `f : (G,X) ↪ (GSp(W,ψ),S)` such that there is a
> family of `G`-invariant tensors `(v_α)_{α∈𝒥₀}` in spaces of the form
> `(W ⊗ W^*)^{⊗m}` (with `m ∈ ℕ`) and of degree not bigger than `2(p−2)`, which
> is `ℤ_(p)`-very well positioned with respect to `ψ` for the group `G`."

This corrects a premise of the probe's own framing: in `PC`, condition (∗) is
*not* "the tensor family's stabilizer must equal the intended group".

**(iv) `PC` §5.1.2 Step 1 — where the recovery equality actually enters, and how
`PC` supplies it (lines 3337–3341).**

> "The subgroup of `GSp(W,ψ)` fixing `(v_α)_{α∈𝒥₀}` might not be `G`.  Let
> `(v_α)_{α∈𝒥}`, with `𝒥 ⊃ 𝒥₀`, be an enlarged family of tensors such that `G`
> is the subgroup of `GSp(W,ψ)` fixing them.  If `𝒥 ∖ 𝒥₀` is finite (we can
> assume this, cf. [De3, 3.1], but it is irrelevant for what follows), then the
> family of tensors `(v_α)_{α∈𝒥}` is essentially finite."

This is decisive on three counts.

1. `PC` states outright that the admissible family need not recover `G` — the
   same warning as `admissible_invariance_does_not_force_recovery` (#11).
2. `PC` supplies recovery by **enlarging** the family, which is exactly the
   two-tier shape of `SeparatedHodgeTensorData` (`admissibleFamily` plus
   `extraLocusFamily`, with recovery required only of the union).
3. The existence of the enlargement is cited to Deligne [De3, 3.1] — the
   characteristic-zero fact that a reductive group is the stabilizer of a finite
   tensor family.  That citation is the input we have not formalized; it is
   `OpenRecovery.deligne_tensor_stabilizer_recovery`.

Consequently:

* **(a)** is *not* supported: nothing already proved here derives recovery.
* **(b)** *is* supported: the inputs are `PC` §5.1.2 Step 1 with [De3, 3.1]
  (existence of the enlarged family with exact stabilizer), plus the
  characteristic-zero differentiation from group-level to Lie-level equality.
  Both are recorded in `RequestProject/Open/RecoveryVsInvariance.lean`.
* **(c)** is *not* supported, and no gap in Vasiu is claimed.  Every place where
  the reconstruction assumes recovery corresponds to a place where `PC` either
  supplies it (iv) or explicitly does not require it (i)–(iii).

## 5. Two secondary observations

* `TwoTierHodgeTensorData` (the *strong* package, #1) is stronger than the
  source requires: `PC` (iv) says the admissible family alone need not recover
  the target.  The module's own docstring already says this, and
  `SeparatedHodgeTensorData` is the source-faithful boundary.  Nothing should be
  migrated back to the strong package.
* All recovery in this tree is at the level of **infinitesimal** stabilizers,
  while `PC`'s equality (iv) is at the level of **group** stabilizers.  The
  change of level is a genuine, currently unformalized step; treating the Lie
  equality as if it were the source's group equality would be a reconstruction
  defect, and is why it is stated separately as
  `OpenRecovery.lie_recovery_of_group_recovery`.

## 6. Deliverables of this prompt

* This report.
* `RequestProject/Open/RecoveryVsInvariance.lean`: three `OPEN` statements,
  unproved, unused by any endpoint —
  `deligne_tensor_stabilizer_recovery`, `lie_recovery_of_group_recovery`,
  `wellPositioned_representedForm`.
* No endpoint changed; no classification changed.
