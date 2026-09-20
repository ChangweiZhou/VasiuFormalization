# Round report: Va3 6.2.3's fields `T`, `G`, `V`, `F` at the actual modular production index

This round continued the `H`/`R`/`P` campaign.  It closed two of the four
outstanding source fields of Va3 Lemma 6.2.3 at the actual modular production
index, and it produced a decisive *negative* result about that index which
changes what the remaining two fields are worth.

Everything below is machine-checked unless it is explicitly marked as *not
formalized*.  The whole library builds (8950 jobs), there is no `sorry`, no new
axiom, and every endpoint listed depends only on `propext`, `Classical.choice`,
`Quot.sound`.

---

## 1. Success metric, answered

| item | value |
| --- | --- |
| source fields of Va3 6.2.3 supplied internally | **15 of 17** (`E`, `C`, `I`, `A`, `K`, `Q`, `H`, `R`, `P`, `hrestrict`, `N`, `SFF`, `T`, `F`, `hp2`) |
| source fields still caller-supplied | **2**: `G` (Va3 3.2.14 at the compact level) and `V` (Va3 Remark 3.2.15 at the compact level) |
| remaining caller arguments of `va3SourceDataProducerFull` | `W : Va3WiringInputs` (8 narrow non-Va3-6.2.3 inputs), `G`, `V` |
| remaining caller arguments of `honestM1WitnessFull` | the above, plus `tower_nonconstant` and `transfer_nontrivial` |
| anti-vacuity results proved this round | 3 (`va3TargetComponentCompactQuotientDataR_proj_isIso`, `va3H_orbitComponent_subsingleton`/`_nonempty`, `not_hasNontrivialTransfer`) |
| `ActualModularProductionInput` fully constructed? | **no** — all 8 of its fields are still caller data; see §5 |
| public endpoint axioms | `propext`, `Classical.choice`, `Quot.sound` |

---

## 2. Part A — `T`: extension-property descent

**Donor inspection.**  None of the named FLT declarations
(`NeronModelPropertyBundle_of_abelianSchemePropertyBundle`,
`neronModelPropertyBundle_of_surjective_genericFibreRestrict_of_henselian`,
`exists_nhds_extension_of_surjective_genericFibreRestrict_of_smooth`,
`exists_opens_extension_of_forall_nhds_extension`,
`existsUnique_extension_of_exists_isLocalization_atPrime`,
`OpenImmersionCriterion`) occurs anywhere in this repository, in
`third_party/`, or in the pinned Mathlib.  A case-insensitive search for
`neronmodel`, `openimmersioncriterion`, `levelmodulipackage`, `gl2laws` and
`FullLevel.` over all `.lean` files returns nothing.  This confirms the earlier
`FLT_FULL_LEVEL_PRODUCER_AUDIT.md`: no donor closure could be built on or
adapted, so nothing in this round rests on one.

**What the general statement costs.**  `Va3ProEtaleExtensionPropertyDescent D`
quantifies over *every* pro-étale cover `q : X ⟶ Y` and asserts that EP passes
from `X` down to `Y`.  Its honest proof needs the normalization of a healthy
regular test scheme in a pro-étale cover of its generic fibre to be again
pro-étale over it (purity of the branch locus / Zariski–Nagata) together with
fpqc descent of morphisms; purity is not available here and is recorded as
`Open` in the project.  The statement was therefore *not* proved in that
generality.

**What was done instead.**  The general clause is applied in exactly one place
in the whole development — at the compact-quotient projection
`C_p ⟶ C_p/𝒽₀` of the field `R`.  That single instance is now the hypothesis:

* new `Va3CompactQuotientExtensionPropertyDescent I A K Q H R`
  (`RequestProject/Conditional/Va3ComponentNormalization.lean`) states only
  `EP (proj ≫ structMor) → EP structMor` for the actual projection of `R`;
* `Va3ProEtaleExtensionPropertyDescent.toCompactQuotient` proves that the old
  general clause implies it, so no generality is lost to any caller who has it;
* `va3CompactQuotientExtensionPropertyDescent_of_isIso` proves it
  unconditionally whenever the compact-quotient projection is an isomorphism,
  by transport of EP along an isomorphism ([Va3, 3.2.3.1 5′)]);
* the field `T` of `Va3Lemma623SourceData` now carries this narrow clause, and
  all consumers (`compactQuotient_extensionProperty`,
  `componentInducedCompactQuotientModel_extensionProperty`,
  `componentInducedCompactQuotientModel_isICM`, `va3Lemma623TransferTheorem`,
  and the two modular producers) were rewired.

**`T` at the actual production index** is
`ActualModularProductionInput.Va3WiringInputs.va3T`, with **no caller
argument**: the compact open subgroup `𝒽₀` carried by the constructed field `H`
acts trivially on the Mumford-descended component at the exact production level
(the already proved `va3H_descendedStabilizerAction_eq_one`, which rests on the
class-set theorem `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`), so the project's finite-level
quotient of `C_p` by `𝒽₀` is `C_p` and its projection is the identity
(`va3TargetComponentCompactQuotientDataR_proj_isIso`).

---

## 3. Part D — `F`: pro-finiteness of the compact-quotient projection

`Va3CompactQuotientProFinite` asks for `IsIntegralHom R.quotient.proj`.

* `va3CompactQuotientProFinite_of_isIso` (general) derives it from
  invertibility of the projection.
* `ActualModularProductionInput.Va3WiringInputs.va3F` is the field at the actual
  index, with **no caller argument**, from the same
  `va3TargetComponentCompactQuotientDataR_proj_isIso`.

This is the genuine compact-open tower of the project, not generic profinite
theory: at this level the tower has one stage, that stage is the identity of
`C_p` — finite étale, hence integral.  No profinite machinery beyond the exact
consumer was built.

---

## 4. The decisive negative result: the transfer at this index is trivial

`Va3Lemma623SourceData.HasNontrivialTransfer` is
`¬ IsIso (targetNormalizationCompactQuotientProjection …)`.  Two new general
lemmas in `Va3ComponentNormalization.lean`,

* `componentInducedCompactQuotientProjection_isIso`, and
* `targetNormalizationCompactQuotientProjection_isIso`,

show that this projection is invertible as soon as the single compact-quotient
projection is.  At the actual modular production index that hypothesis is a
theorem, so

```text
ActualModularProductionInput.not_hasNontrivialTransfer :
  ∀ W G V, ¬ (M.va3SourceDataProducerFull W G V).HasNontrivialTransfer
```

is **proved**.  Consequences, stated plainly:

* the final-assembly item "prove `HasNontrivialTransfer` from the actual
  nontrivial cover/quotient" is not merely open — it is **refuted** at this
  index;
* `honestM1WitnessFull` therefore cannot be instantiated at the actual modular
  production datum, whatever the two remaining fields `G` and `V` are;
* the reason is structural and is now visible: the toric class set is a
  singleton at the exact production level, hence `𝒽₀` acts trivially, hence the
  compact quotient is not a quotient at all.

Two further degeneracy facts were proved to make the situation explicit
(`StandardModularVa3TargetStabilizer.lean`):

* `va3H_orbitComponent_eq_univ` — every connected-component range of the actual
  target generic Shimura variety is the whole space;
* `va3H_orbitComponent_subsingleton`, `va3H_orbitComponent_nonempty` — Va3's
  Hecke-translate index set is a singleton here, so the component-induction
  coproduct of Va3 6.2.3 has exactly one summand.

---

## 5. Parts B, C, E — what was *not* achieved, and exactly why

### Part B — `G` (Va3 3.2.14 at the compact level)

*Not proved, and there is concrete evidence against it at this index.*  The
following is the mathematical situation; **the chain below is not formalized**
and is recorded as an obstruction, not as a theorem.

With the singleton Hecke index of §4, the morphism whose generic fibre `G`
must be an open and closed immersion is, up to the constructed isomorphisms,
the map `C_p ⟶ 𝓜` over the target prime, and generically it is the
repository's toric-target-to-adjoint comparison
`ModularGenericPackage.targetToAdjoint`.  That comparison is the composite of

* `targetToCover`, an isomorphism (the class-set theorem), and
* `coverToAdjoint`, the degree-two quotient `Spec R ⟶ Spec R^σ` by the deck
  involution of `StandardModularAdjointGenericObject`,

and `ModularGenericPackage.targetToAdjoint_not_isIso` is a **theorem** of this
repository.  A surjective open immersion is an isomorphism, and
`Spec R ⟶ Spec R^σ` is surjective (integral, injective on rings).  So as soon
as one formalizes (i) the identification of the generic compact-level morphism
with `targetToAdjoint` through
`targetGenericToBaseChangeLift`/`descendedTargetGenericComparison_toAmbient`
and the singleton coproduct, and (ii) surjectivity of `coverToAdjoint`, one
obtains `¬ G` at this index.

The honest reading is that the modular realisation chosen here puts the
*quotient* morphism where Va3 6.2.3 needs a subgroup inclusion `G₂ ⊂ G`; the
ambient model of the production datum is the adjoint model, and the toric
target maps onto it two-to-one rather than into it.  `G` should therefore not
be expected at this index, and this is consistent with §4.

### Part C — `V` (Va3 Remark 3.2.15 at the compact level)

*Not derived.*  The requested FLT `OpenImmersionCriterion` is not present in
the repository (§2), so the derivation would have to be built here.  The route
is identified precisely, entirely from machinery that **is** present, and is
recorded so that a later round can execute it:

1. from the generic open-and-closed immersion `g = genericFibreMap φ`, build
   the two-summand clopen decomposition `M₂_K ≅ M₁_K ⊔ Z` of the ambient
   generic fibre (`isOpenImmersion_sigmaDesc`,
   `Surjective.sigmaDesc_of_union_range_eq_univ`,
   `isIso_iff_isOpenImmersion_and_surjective` — all present);
2. feed that into `NormalFlatGenericClopenExtensionTheorem.extend` — available
   unconditionally at this index as `va3NormalFlatGenericClopenExtensionN` — to
   get a disjoint healthy-regular open cover `V₀ ⊔ V₁` of the *integral*
   ambient model whose generic pieces are the two summands;
3. prove EP for `V₀.ι ≫ f₂` using `targetGenericFibre_dense` and
   `scheme_range_subset_closed_of_denseRange_fac` (both present), so that `V₀`
   is an integral canonical model;
4. conclude by `ICMGeometry.icm_uniquely_isomorphic` plus EP uniqueness that
   `φ` is the comparison isomorphism followed by the clopen inclusion, hence an
   open and a closed immersion.

Step 3 is the substantial one.  Note that, by §5/Part B, the *input* `G` of
this derivation is itself in doubt at the actual index, so executing it would
not by itself unlock the modular M1 witness.

### Part E — deconditioning `ActualModularProductionInput`

*Not achieved; blocked for a verified reason.*  The structure still asks the
caller for its eight fields (`baseModel`, `baseModel_isICM`, `baseTower`,
`coverPresentation`, `toBase_etale`, `toBase_surjective`, `coverModel_isICM`,
`coverModel_connected`).  Replacing them requires an arbitrary-finite-level
producer of integral canonical models of modular curves.  The proposed donor
`ModularCurve.FullLevel.exists_levelModuliPackageAbs_restrictScalars_gamma0Pow`
and `FullLevel.gl2Laws_of_not_dvd` do not exist in this repository or in the
pinned Mathlib (verified by search, §2), and constructing such a producer from
scratch is the full moduli theory of modular curves, which is out of reach of
this round.

---

## 6. Files touched

* `RequestProject/Conditional/Va3ComponentNormalization.lean` — new narrow
  descent clause and its two producers; new invertibility lemmas for the
  assembled compact-quotient projection and for the transfer output; rewiring
  of the field `T`.
* `RequestProject/Vasiu/StandardModularVa3TargetCompactQuotient.lean` —
  `va3TargetComponentCompactQuotientDataR_proj_isIso`.
* `RequestProject/Vasiu/StandardModularVa3TargetStabilizer.lean` — the
  singleton Hecke-translate index.
* `RequestProject/Vasiu/StandardModularVa3SourceFields.lean`,
  `RequestProject/Vasiu/StandardModularVa3SourceExtensionData.lean` — producer
  signatures follow the new field type.
* `RequestProject/Vasiu/StandardModularActualProductionIndex.lean` — `va3T`,
  `va3F`, the shortened producer and witness signatures, and
  `not_hasNontrivialTransfer`.
