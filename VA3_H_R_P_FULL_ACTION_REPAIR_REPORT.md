# Round report: repairing Va3 6.2.3's fields `H`, `R`, `P` with the full prime-to-`p` Hecke action

This round acts on the controlling diagnosis that the previous production
interpretation of Va3 6.2.3's component stabilizer was wrong: it replaced the
ambient group `G₂(𝔸_f^p)` by its toric factor, observed that the toric
connected-component class set is a singleton, and concluded that the action on
the selected component is trivial.

Everything stated below as a theorem is machine-checked in the repository with
no `sorry` and no new axiom; every new endpoint depends only on `propext`,
`Classical.choice`, `Quot.sound`.  Everything not formalized is marked
explicitly as *not formalized*.

---

## 1. Summary of what changed

| item | before | after |
| --- | --- | --- |
| ambient group of field `H` | `𝔾ₘ(𝔸_f)` (toric factor only) | `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f) = ModularCurveToricTarget.group.Points 𝔸_f` |
| ambient action | class-set relabelling only, *proved to be the identity* | class-set relabelling **times** the deck (determinant) part of the level-three Hecke action; **not** the identity whenever the determinant character is nontrivial |
| compact open subgroup `𝒽₀` | toric principal level-three subgroup | `toricTargetPrimeToPFiniteAdelicLevel p hp 3`, the actual prime-to-`p` principal level-three compact open subgroup **of `G₂(𝔸_f)`** |
| `R.proj` | the identity, by construction | no longer forced: `va3RFull_proj_not_isIso_of_chi` proves that *no* quotient by `𝒽₀` has invertible projection as soon as one element of `𝒽₀` acts |
| clause of field `P` | `𝒽₀ ⊆ ker (G₂(𝔸_f^p) → G(𝔸_f^p))`, satisfiable only after shrinking the ambient group to a kernel factor | `𝒽₀` acts trivially on the ambient generic fibre, satisfiable — and here *proved* — for the whole group |
| ledger | 15 of 17 fields internal | `T`, `F` withdrawn; `H`, `R`, `P` re-banked over the full ambient group: 13 of 17, see §6 |

New modules:

* `RequestProject/Vasiu/StandardModularDeckTargetAction.lean`
* `RequestProject/Vasiu/StandardModularVa3FullHeckeStabilizer.lean`
* `RequestProject/Vasiu/StandardModularVa3QuotientNontriviality.lean`
* `RequestProject/Vasiu/StandardModularVa3FullCompactQuotient.lean`
* `RequestProject/Vasiu/StandardModularVa3FullFiniteAdelicMap.lean`
* `RequestProject/Vasiu/StandardModularVa3FullProducer.lean`

Modified: `RequestProject/Vasiu/StandardModularActualProductionIndex.lean`
(accounting rollback, regression labelling, banked producer),
`RequestProject/Conditional/Va3ComponentNormalization.lean` (the clause of the
field type `Va3FiniteAdelicMapCompatibility`, see §5),
`RequestProject/Vasiu/StandardModularVa3FiniteAdelicMap.lean` (the rejected
toric field `P`, migrated to the corrected clause).

---

## 2. Part A — the pinned external FLT development

The pinned donor `anthropics/fermats-last-theorem`, commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, was fetched and searched in full
(60 478 Lean files, not only the vendored subtree under `third_party/`).  All
of the named declarations exist there; their exact shapes were inspected:

* `ModularCurve.FullLevel.GL2Laws q M'` (`Definitions/Def_ModularCurve_FullLevelJacobian.lean`)
  asserts the existence of a monoid homomorphism
  `GL₂(ℤ/q) →* AddMonoid.End (Jac q M')` restricting to the `SL₂(ℤ)`-action on
  `Γ₀(M')` and to the diamond operators `⟨d⟩` on the determinant-diagonal
  elements; `ModularCurve.FullLevel.gl2Laws_of_not_dvd` proves it for `¬ q ∣ M'`.
* `ModularCurve.FullLevel.levelAutBar` is the level automorphism of the
  full-level function field attached to `γ ∈ SL(2,ℤ)`, defined by a choice over
  the predicate `IsLevelAutBar` (with `AlgEquiv.refl` as fallback);
  `levelAutBar_mul` is used only through that predicate.
* `ModularCurve.FullLevel.det_eq_of_ker_classify_act_eq_of_relabel_gamma0Pow`
  concludes `g₁.det = g₂.det` in `ZMod ℓ` and in `ZMod q` from the equality of
  the classifying kernels of two relabelled points: **the determinant is
  exactly the invariant separating level relabellings on components**.
* `ModularCurve.FullLevel.exists_forall_weilPairing0_eq_of_eq_map_classify_rigidDataPow`
  produces a constant `c` such that the Weil pairing of the level basis equals
  `c` on a whole component: **the component label is the Weil-pairing
  (determinant) datum**.
* `componentChart_integers_eq_of_isCurveOver_of_over_of_comap_levelAutBar_eq`,
  `arithmeticGalois_smul_mem_drinfeldRing_iff_of_componentChart` and their
  level-`3`-style specializations, and `LevelModuliPackageAbs`
  (`Definitions/Def_ModularCurve_LevelModuliPackageAbs.lean`) with its
  base-change results, were inspected as well.

**Nothing was ported, and the reason is recorded rather than assumed.**  The
donor is Lean 4.33.1 / Mathlib v4.33.0 while this project is pinned to 4.28.0;
the statements above are phrased in an analytic/Drinfeld-moduli infrastructure
(`Jac`, `fieldBar`, `rigidDataPow`, `LevelTransport`, `GroupLaws`,
`chartAlgFin`, q-expansions of modular forms) whose transitive definition
closures run to hundreds of modules each, none of which has any counterpart in
this repository's Hopf-algebra/represented-group formalization of Shimura data.
A minimal useful closure could not be isolated.

What *was* taken from the donor is mathematical guidance, and it is recorded in
`docs/FLT_REUSE_LEDGER.md`: the `GL₂(ℤ/N)`-action on a full-level modular curve
is generated by an `SL₂`-part together with a determinant (diamond) part, and
the determinant is precisely the component/Weil-pairing invariant.  That is the
design followed in Parts B and C below.  No code, no axiom and no dependency
was imported.

---

## 3. Parts B and C — the reconstructed ambient group, action and field `H`

### 3.1 The fallacy, as a theorem

`StandardModularDeckTargetAction` constructs the actual deck involution `σ` of
the fine level-three cover (`B ↦ B + C`, `C ↦ -C`, already in the repository as
`StandardModularDeckInvolution.sigmaRingHom`) as an actual automorphism **over
the arithmetic generic base**, proves it is an involution and that it is not
the identity, and transports it to the toric target through the proved
class-set isomorphism.  The regression theorem requested in Part B is

```text
StandardModularDeckTargetAction.componentLabelTrivial_not_autTrivial :
  (∀ g : ToricIdeleGroup, toricComponentAction p hp g = 1) ∧
    ∃ gamma : FiniteLevel.AutOver (targetGenericObject p hp).structureMorphism,
      gamma ≠ 1 ∧ gamma * gamma = 1
```

— at the exact production level the component-label action **is** trivial, and
the automorphism group of the very same scheme over the very same base
nevertheless contains a non-identity element of order two.  Label-triviality
therefore does not imply scheme-automorphism-triviality.

Also proved there: `deckQuotient_proj_not_isIso`, i.e. the quotient of the
generic cover by this deck action is the repository's already constructed
cover-to-adjoint morphism `Spec R ⟶ Spec R^σ`, which is *not* an isomorphism.

### 3.2 The rebuilt field `H`

`StandardModularVa3FullHeckeStabilizer` builds

```text
ActualModularProductionInput.va3TargetComponentStabilizerDataHFull :
  (chi : G₂(𝔸_f) →* Multiplicative (ZMod 2)) → … →
    Va3TargetComponentStabilizerData …
```

with

1. **ambient group** `FullAmbientGroup = ModularCurveToricTarget.group.Points 𝔸_f`,
   i.e. the actual `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)` of Va3 §3.2.7(3), with its
   actual topology `toricTargetFiniteAdelePointTopology`;
2. **ambient action** `fullTargetAction = labelAction ⋅ deckTargetAction ∘ χ`:
   the class-set relabelling of the copies of the Hodge cover, times the deck
   (determinant) part acting *inside* the selected component;
3. **selected component**: the target component of the production datum, which
   at this level is the whole target scheme;
4. **stabilizer**: all of `G₂(𝔸_f)` — justified, not assumed: every element
   preserves the unique component; this is the *only* thing the class-set
   computation is used for;
5. **openness** of the stabilizer: immediate for `⊤`;
6. **restricted action** on the component and 7. **its compatibility** with the
   ambient action: both as required by the field type;
8. **compact open subgroup**: the actual prime-to-`p` principal level-three
   compact open subgroup `toricTargetPrimeToPFiniteAdelicLevel p hp 3` of
   `G₂(𝔸_f)`, compact and open by the repository's proved theorem;
9. **component transitivity / cover**: proved as before from connectedness.

No trivial action is used anywhere.  The character `χ` is an explicit
parameter, documented as the level-three determinant (Weil-pairing) character
of [Va3, §3.2.3(1)] — the analogue of the donor's diamond part.  It is a
parameter because pinned Mathlib has no reduction-mod-`3` character of the
finite ideles and this repository has no moduli interpretation of the fine
level-three coordinate ring; constructing it honestly requires the unique
factorization `𝔸_f^× = ℚ^×_{>0} × Ẑ^×` and the residue map at `3`, which is
identified below as the next concrete task.  Nothing is assumed about `χ`: the
nontriviality statements carry it as a hypothesis, and `χ = 1` recovers the
(correct but uninformative) label-only action.

Proved consequences:

* `va3HFull_genericAction_ne_one` — if `χ g ≠ 1` then `g`, as an element of the
  component stabilizer, acts on the selected component by a **non-identity**
  automorphism (Part F, check 1);
* `va3HFull_compactOpen_genericAction_eq_one_of_level` — if `χ` vanishes on the
  principal level-three subgroup then `𝒽₀` acts trivially.  This is the honest
  reason the compact quotient can still collapse at this index: the model is
  *already* at level three, and `g ≡ 1 (mod 3)` forces `det g ≡ 1 (mod 3)`.  It
  is a statement about the actual group and the actual level, not a consequence
  of replacing `G₂(𝔸_f^p)` by a torus.

---

## 4. Part D — `R` as a genuine quotient

`StandardModularVa3QuotientNontriviality` proves two general facts and one
consequence at the production index:

* `ICMGeometry.extendGenericAction_ne_one` — the extension property of
  [Va3, §3.2.3(1)] is **faithful**: an element acting nontrivially on the
  generic fibre extends to a non-identity automorphism of the integral model.
  (The rejected specialization used only the opposite implication.)
* `FiniteLevelQuotientNontriviality.finiteLevelQuotient_proj_not_isIso_of_action_ne_one`
  — if one element of `𝒽₀` acts nontrivially on the model, then the projection
  of **any** finite-level quotient by `𝒽₀` fails to be an isomorphism.
* `va3RFull_proj_not_isIso_of_chi` — at the actual index, over the rebuilt `H`:
  if some element of the chosen compact open subgroup has nontrivial
  determinant character, then no field `R` over that `H` has invertible
  `R.proj`.

So `R.proj` is no longer definitionally the identity, and it cannot be an
isomorphism except through a source-level fact about `χ` on `𝒽₀` (Part F,
checks 2 and 5: `not_hasNontrivialTransfer` is no longer derivable from
`R.proj` being invertible unless that source-level fact is supplied).

**Constructed.**  `StandardModularVa3FullCompactQuotient` builds the field over
the full ambient group and settles the dichotomy:

* `va3HFull_descendedStabilizerAction_eq_one_of_level` — if the chosen level
  lies in `ker χ` then it acts trivially on the Mumford-descended component
  `C_p`.  The hypothesis is a *source-level* statement about the actual group
  (`g ≡ 1 mod 3 ⇒ det g ≡ 1 mod 3`), not a consequence of shrinking the
  ambient group;
* `va3TargetComponentCompactQuotientDataRFull` — **Va3 6.2.3's field `R` over
  the full ambient group** `G₂(𝔸_f)`, with the actual compact open subgroup
  `𝒽₀ = toricTargetPrimeToPFiniteAdelicLevel p hp 3`;
* `va3RFull_proj_isIso_of_chi_trivial` — in that branch the projection is the
  identity, and the report of that fact now names the hypothesis responsible;
* `va3RFull_dichotomy` — if instead some element of `𝒽₀` has `χ ≠ 1`, then no
  field `R` over the rebuilt `H` has invertible projection.

So `R` is no longer built from an action that was *made* trivial by replacing
the group: it is built over the actual group and the actual level, and the
collapse is attributable to a single identified source-level hypothesis, while
the ambient action itself still contains non-identity scheme automorphisms
(`va3HFull_genericAction_ne_one`).

What remains open is the *other* branch: with a larger compact open subgroup
meeting a nontrivial determinant class (for instance the full integral level
`GL₂(Ẑ) × 𝔾ₘ(Ẑ)`), the expected quotient is the cover-to-adjoint degree-two
quotient by the deck involution, and producing the field `R` there requires the
quotient of the **integral** Mumford-descended component `C_p` by that
order-two action; the repository has the quotient universal property only for
affine targets of the *generic* object (`adjoint_universal_property_affine`).
Constructing the integral quotient — or proving `C_p` affine — is the next
concrete task. *(Not formalized.)*

The already proved degree-two cover→adjoint quotient is confirmed as the right
guide: the relevant order-two deck involution does **not** lie in the principal
level-three subgroup; it is exactly the piece by which the adjoint level is
larger than the image of the cover level.

---

## 5. Part E — the finite-adelic map, and the corrected clause

The field type `Va3FiniteAdelicMapCompatibility` demanded, besides equivariance
of the generic map, the clause

```text
compactOpen_mem_ker : ∀ gamma ∈ 𝒽₀, finiteAdelicMap gamma = 1,
```

i.e. that the compact open subgroup lie in the kernel of
`G₂(𝔸_f^p) → G(𝔸_f^p)`.

Two facts settle what to do with it.

1. The clause is consumed in exactly two places
   (`targetComponentMap_compact_invariant`,
   `targetComponentToAmbient_compact_invariant`), and both need only
   triviality of the **action** of the image of `𝒽₀` on the generic fibre of
   the ambient model.
2. Va3 6.2.3 does not require `𝒽₀ ⊆ ker`; it requires `𝒽₀` to be a compact
   open subgroup of `𝒽` with pro-étale quotient.  For the actual ambient group
   the kernel clause cannot be met: the kernel of
   `(GL₂ × 𝔾ₘ)(𝔸_f) → PGL₂(𝔸_f)` is central and contains no open subgroup of
   `G₂(𝔸_f)`.  That is exactly why the earlier round shrank the ambient group
   to the toric factor.  *(The impossibility statement itself is not
   formalized: it needs openness/closedness facts about represented adelic
   point groups that pinned Mathlib does not provide.)*

The field type was therefore **migrated in place** to the corrected clause

```text
compactOpen_actsTrivially : ∀ gamma ∈ 𝒽₀,
  baseGenericAction (finiteAdelicMap gamma) = 1,
```

which is implied by the old one, suffices for both consumers, and is
satisfiable for the full ambient group.  The rejected toric field `P` still
satisfies it (it is retained as a regression), and the whole project rebuilds
against the new clause.

`StandardModularVa3FullFiniteAdelicMap` then constructs the field over the
whole group:

* `fullFiniteAdelicMap` — the `𝔸_f`-points homomorphism of the production
  datum's own map of Shimura pairs `targetToBase : GL₂ × 𝔾ₘ ⟶ PGL₂`, defined
  on **all** of `G₂(𝔸_f)`;
* `fullFiniteAdelicMap_toTorus` — the rejected homomorphism is literally the
  restriction of this one along the toric inclusion, i.e. the precise sense in
  which the earlier round restricted the ambient group to a factor known a
  priori to lie in the kernel;
* `fullFiniteAdelicMap_mem_adjointLevel` — **the corrected kernel statement**:
  the image of `𝒽₀` under the actual homomorphism lies in the adjoint
  prime-to-`p` principal level subgroup of the same index.  It is proved from
  the repository's own
  `toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint`;
* `va3FiniteAdelicMapCompatibilityPFull` — **Va3 6.2.3's field `P` over the
  full ambient group**, whose compact-open clause is discharged by the previous
  item together with the source datum that the ambient integral model is of
  that adjoint level.  The equivariance clause is the source datum of
  [Va3, §2.4], now stated for the *nontrivial* full ambient action rather than
  discharged by triviality of both sides.

---

## 6. Accounting

The producer `va3SourceDataProducerFull` and everything it rests on
(`Va3WiringInputs.va3H`, `va3R`, `va3P`, `va3T`, `va3F`, `honestM1WitnessFull`,
`not_hasNontrivialTransfer`) is retained **only as a regression for the
rejected toric-only specialization**, and is documented as such in the source.

Two producers now exist beside it.

```text
ActualModularProductionInput.va3SourceDataProducerBanked
```
— the conservative rollback: `H`, `R`, `P`, `T`, `F`, `G`, `V` are caller
arguments, and the internal fields are the banked baseline `E`, `C`, `I`, `A`,
`hrestrict`, `N`, `hp2` (**7**, unconditional) together with `K`, `Q`, `SFF`
(**3**, conditional on the narrow caller inputs `hproj`, `hsurj`) — **10 of
17**.

```text
ActualModularProductionInput.va3SourceDataProducerFullHecke
```
— the restored ledger: the same ten, **plus** `H`, `R`, `P` rebuilt over the
full ambient group `G₂(𝔸_f)` (`Va3FullHeckeInputs.va3HFull`, `va3RFull`,
`va3PFull`) — **13 of 17**.  Caller fields: `T`, `F`, `G`, `V`.

`T` and `F` are deliberately *not* restored.  Their only available derivation
is from `IsIso R.proj`, which is the degeneracy the diagnosis rejected; in the
branch where `χ` is nontrivial on `𝒽₀` that derivation is provably unavailable
(`va3RFull_dichotomy`).

The extra source inputs of `Y : Va3FullHeckeInputs W` — `χ`, the three ambient
topological-group hypotheses of [Va3, §2.1] for `G₂(𝔸_f)`, `hchi`,
`hbaseLevel`, `hequiv` — are narrow source data, none of them a field of
Va3 6.2.3.

---

## 7. Part F — hostile consistency checks, answered

| check | status |
| --- | --- |
| 1. the actual action contains a non-identity automorphism at the chosen finite level | **proved**, conditional on `χ` being nontrivial: `va3HFull_genericAction_ne_one`; unconditionally, a non-identity automorphism of the target over the base exists: `componentLabelTrivial_not_autTrivial` |
| 2. `R.proj` is not definitionally the identity | **proved** in the strong form `va3RFull_proj_not_isIso_of_chi`: with a nontrivially acting `𝒽₀` no quotient projection is even invertible.  In the complementary branch `va3RFull_proj_isIso_of_chi_trivial` records the collapse together with the hypothesis responsible for it |
| 3. the compact quotient removes the residual deck symmetry of the cover→adjoint map | **partially**: the deck quotient of the generic cover is the adjoint object and is not an isomorphism (`deckQuotient_proj_not_isIso`), and `va3RFull_dichotomy` shows that a level meeting the deck class forces a non-invertible compact projection; the *construction* of that integral compact quotient is still open (§4) |
| 4. the generic quotient map after `R` has the right direction for Va3 3.2.14 | **unchanged and still adverse**: the constructed comparison is the surjective degree-two `targetToAdjoint`, i.e. the toric target maps *onto* the adjoint model, where 3.2.14 needs an open-closed immersion into it (`ModularGenericPackage.targetToAdjoint_not_isIso`) |
| 5. `not_hasNontrivialTransfer` no longer derivable merely from `R.proj` being an isomorphism | **holds**: the old theorem is explicitly scoped to the rejected specialization, and over the rebuilt `H` invertibility of `R.proj` is no longer automatic — it fails outright in the branch of `va3RFull_dichotomy` where `𝒽₀` meets a nontrivial determinant class |

Old degeneracy theorems were **not** deleted: `va3H_genericAction_eq_one`,
`va3H_descendedStabilizerAction_eq_one`,
`va3TargetComponentCompactQuotientDataR_proj_isIso`,
`va3H_orbitComponent_subsingleton`, `toricFiniteAdelicMap_eq_one`,
`va3FiniteAdelicMapCompatibilityP` and `not_hasNontrivialTransfer` all remain,
now labelled as regressions for the rejected toric-only specialization.

---

## 8. Verification

Focused builds after each of `H`, `R`, `P`, then the full project build:
`Build completed successfully (8955 jobs)`, no `sorry`, no new axiom.  Printed
axioms — every endpoint below depends on exactly `propext`,
`Classical.choice`, `Quot.sound`:

| declaration | role |
| --- | --- |
| `deckCoverAut_ne_one`, `deckTargetAction_generator_ne_one` | the deck involution is a non-identity scheme automorphism |
| `componentLabelTrivial_not_autTrivial` | the Part-B regression: label-triviality does not imply automorphism-triviality |
| `deckQuotient_proj_not_isIso` | the degree-two cover→adjoint quotient is not an isomorphism |
| `va3TargetComponentStabilizerDataHFull` | corrected `H` |
| `va3HFull_genericAction_ne_one`, `va3HFull_compactOpen_genericAction_eq_one_of_level` | its nontriviality, and the exact reason the level can still act trivially |
| `va3TargetComponentCompactQuotientDataRFull` | corrected `R` |
| `va3RFull_proj_not_isIso_of_chi`, `va3RFull_dichotomy`, `finiteLevelQuotient_proj_not_isIso_of_action_ne_one`, `extendGenericAction_ne_one` | `R.proj` |
| `va3FiniteAdelicMapCompatibilityPFull` | corrected `P` |
| `fullFiniteAdelicMap_mem_adjointLevel`, `fullFiniteAdelicMap_toTorus` | the actual finite-adelic compatibility statements |
| `va3SourceDataProducerFullHecke`, `va3SourceDataProducerBanked` | the two producers |

Reported facts:

* **exact ambient group**: `ModularCurveToricTarget.group.Points RationalFiniteAdeleRing`,
  i.e. `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`, with the represented finite-adelic point
  topology.
* **exact compact-open subgroup**: `toricTargetPrimeToPFiniteAdelicLevel p hp
  (ModularPrincipalLevelIndex.three p hp hp5)` — the prime-to-`p` principal
  level-three compact open subgroup of `G₂(𝔸_f)`, proved compact and open.
* **is `R.proj` iso or non-iso?**  Not forced either way; determined by a
  source-level dichotomy (`va3RFull_dichotomy`).  Non-iso whenever `𝒽₀` meets a
  nontrivial determinant class; the identity when `χ` vanishes on `𝒽₀`, which
  is the case for the principal level-three subgroup because `g ≡ 1 (mod 3)`
  forces `det g ≡ 1 (mod 3)` and the model is already at level three.
* **exact deck group/action**: `ℤ/2` generated by the deck involution
  `σ : B ↦ B + C, C ↦ -C` of the fine level-three coordinate ring, acting on
  `Spec R` over the arithmetic generic base with invariants `R^σ` and quotient
  the adjoint generic object.
* **updated source-field count**: **13 of 17** internal in
  `va3SourceDataProducerFullHecke` (7 unconditional baseline, 3 conditional on
  `hproj`/`hsurj`, and `H`, `R`, `P` over the full ambient group); `T`, `F`,
  `G`, `V` remain caller fields.  The conservative
  `va3SourceDataProducerBanked` (10 of 17) is retained.
* **is `G` now mathematically plausible?**  No.  The direction problem of §7.4
  persists and is independent of the repair: the constructed generic comparison
  at this index is a surjective degree-two quotient onto the adjoint model, not
  an open-closed immersion into it.  Work on `G` remains blocked, as
  instructed.
