# Hostile audit of the fixed modular model-geometry boundary, and Va3 6.2.3's field `C`

Scope: `StandardModularFixedModelBoundary.modularModelGeometryBoundary` as the
definitive replacement of the old caller-selected `B`, at the indices modular
`M1` actually consumes.

Everything called *proved* below is a `sorry`-free Lean declaration that builds
in this project and depends only on `propext`, `Classical.choice`, `Quot.sound`.
Everything called *classical* is an argument in the literature which is **not**
formalized here; it is labelled as such wherever it is relied on.

---

## Step A — the exact production indices

`M1Production.fixedModularTransferData` consumes exactly four generic Shimura
objects, enumerated (and proved to be the ones consumed) in
`RequestProject/Vasiu/StandardModularFixedBoundaryLevelAudit.lean`:

| role | group | finite adelic level | datum | reflex field | prime |
|---|---|---|---|---|---|
| Hodge cover (source) | `ModularCurveShimura.rationalGroup` = `GL₂` | `standardModularCoverPrimeToPFiniteAdelicLevel … (three)` = `H_p K^p(3)` | `.cover` | `ℚ` | `basePrime p hp` |
| Hodge cover at its own prime | `GL₂` | the same | `.cover` | `ℚ` | `coverPrime = basePrime` |
| adjoint / base | `ModularCurveShimura.adjointGroup` = `PGL₂` | `standardModularAdjointPrimeToPFiniteAdelicLevel … (three)` | `.adjoint` | `ℚ` | `basePrime p hp` |
| toric target | `ModularCurveToricTarget.group` = `GL₂ × Gₘ` | `toricTargetPrimeToPFiniteAdelicLevel … (three)` | `.target` | `ℚ` | `targetPrime = basePrime` |

`genericShimuraVariety_index_blind` (proved) shows the fixed interpretation does
not read the group, level or datum; `coverObject_eq_levelThree`,
`adjointObject_eq_levelThree`, `targetObject_eq_levelThree` (proved) show that
all four indices therefore carry the *same* fine level-three modular scheme.

Three distinctions must be kept apart, and are:

* **equality of reflex fields** — proved (`reflexField_eq_rat`): all three data
  have reflex field `ℚ`.  This alone identifies nothing.
* **isomorphism of generic Shimura varieties** — a statement about schemes; the
  fixed boundary *asserts* it at every pair.
* **quotient maps between distinct Shimura varieties** — what a non-injective
  group morphism induces in general.

## Step B — which identifications are legitimate

### B.1 Cover at `basePrime` vs. cover at `coverPrime`: legitimate

The two records are the same prime of the same field, so this is an equality of
indices, not a claim about Shimura varieties.

### B.2 Toric target vs. Hodge cover: legitimate (classically), and used

The previous round's regression observed that
`ModularCurveToricTarget.toCover : GL₂ × Gₘ ⟶ GL₂` is not injective on rational
points and concluded that the identification of the target with the cover was a
defect.  **That inference is not valid**, and this round corrects it:
non-injectivity of the group morphism does not imply that the two generic
Shimura varieties differ.  Va3 §3.2.7(3)'s toric-part replacement is designed so
that they do not.

`RequestProject/Vasiu/StandardModularToricTargetGenericIdentificationAudit.lean`
proves the arithmetic content, at the exact production level:

* `toricTarget_torusComponent_h_eq_trivialTorusH` — the `Gₘ`-component of the
  target datum's Deligne homomorphism is *trivial*, so the Hodge domain of
  `(G₂,X₂)` is that of `(G₁,X₁)` and the toric factor can contribute only
  connected components;
* `toricTargetLevel_eq_inf`, `toricTargetLevel_torusComponent` — the production
  level is the product level, its toric component being the assembled principal
  level-three subgroup of the finite ideles (integral everywhere, `≡ 1 mod 3`
  away from `p`);
* `toCover_pointsMap_surjective_on_levels` — the projection carries the toric
  level onto the `GL₂` level, so the toric factor neither shrinks nor enlarges
  the level in the `GL₂` direction;
* `units_zmod_three_eq_one_or_neg_one`, `zmod_three_ne_zero_eq_globalUnit` —
  `(ℤ/3)ˣ` is exhausted by the reductions of the *global* units `±1` of `ℚ`.

Classically (class number one, `𝔸_f^× = ℚ^× · Ẑ^×`, not formalized here) these
facts say that the toric class set `ℚ^× \ 𝔸_f^× / H₂^{tor}` is trivial and hence
that the projection `Sh_{H₂}(GL₂ × Gₘ, X × {pt}) → Sh_{H₁}(GL₂, X)` is an
isomorphism of canonical models over `ℚ`.  Attaching the same scheme to the two
indices is therefore an implementation of canonically isomorphic objects, not a
collapse of genuinely different ones.

### B.3 Adjoint/base vs. Hodge cover: status **undetermined**, stipulation stands

The adjoint object is related to the cover by the central quotient
`GL₂ ⟶ PGL₂`, whose restriction to the derived group has the nontrivial central
kernel `μ₂` (`ModularCurveToricTarget.mem_kernel_points_iff_mu2`, proved on
points).  This round does **not** settle whether the two generic Shimura
varieties are canonically isomorphic at the production levels:

* the previous round's argument — the group morphism is not injective on
  rational points — is *not* sufficient, exactly as B.2 shows;
* the mechanism of B.2 has a plausible analogue here (the fibres of
  `Sh_H(GL₂) → Sh_{H^{ad}}(PGL₂)` are governed by a central class set of the
  same shape), but carrying it out needs the adjoint level `H^{ad}`, the
  π₀/positivity bookkeeping of `GL₂(ℚ)⁺` versus `PGL₂(ℚ)⁺`, and the canonical
  models themselves — none of which is formalized here.

So the identification made by the fixed boundary at the `.adjoint` index remains
a *stipulation*: not derived from any theorem in this repository, and not
refuted either.  It stays recorded in `StandardModularFixedBoundaryLevelAudit`,
with the correction that the recorded non-injectivity does not by itself
establish a defect.

What depends on it: `CorrectedPreabelianTransferData.baseModel_isICM`, i.e. the
statement that the fixed integral fine level-three model is the integral
canonical model at the adjoint index
(`StandardModularFixedModelBoundary.modularIntegralLevelThreeModel_isICM`).

What does **not** depend on it: Va3 6.2.3's component comparison, whose type
mentions only the target and cover generic objects (see Step D).

## Step C — repair status

No arbitrary `ModelGeometryBoundary B` was restored, and no dummy scheme was
introduced at any index.

A datum-aware fixed boundary was analysed and **not** built, for a structural
reason that is worth recording: `ModelGeometryBoundary.finiteMapFunctoriality`
is *total* — it must produce a morphism `Sh(X₂) ⟶ pullback Sh(X₁)` for every
finite map of Shimura quadruples, at every pair of data.  If the `.adjoint`
index carried an honest finite quotient `Q` of the level-three scheme, the pairs
with source `.adjoint` and target `.cover`/`.target` would require a morphism
`Q ⟶ X(3)`, which does not exist canonically.  Making the interpretation
datum-aware therefore requires specializing the modular `M1` carrier away from
`ModelGeometryBoundary` (a rewrite of `CorrectedPreabelianTransferData` and of
every Va3 package built over it), not a local change to the boundary.  That
remains open, and is the honest reason the `.adjoint` defect is recorded rather
than fixed in this round.

## Step D — Va3 6.2.3's field `C`

`RequestProject/Vasiu/StandardModularVa3ExactComponentComparison.lean` closes
`C` with no caller argument at the exact production index:

* `exactCoverComponent` — the cover-side component, *constructed* as the
  transport of the target component (not selected);
* `exactComparison` — the comparison isomorphism, the restriction of the
  base-changed finite Shimura morphism at the target/cover pair of B.2;
* `exactVa3ComponentComparison` — the resulting
  `Va3GenericComponentComparison D (targetReflexGaloisBase D)`;
* `M1Production.fixedModularVa3ComponentComparison` — its evaluation at
  `fixedModularTransferData`.

Its ingredients are the ones the project had already proved: the trivial
reflex-generated Galois base `E`; the canonical component of the connected fixed
generic object (the component containing the standard Hodge/CM base point, not a
caller parameter); Va3's actual comparison base `K₀ = Frac(W(𝔽̄_p))`; and the
`K₀`-level geometric-connectedness clause, which is the theorem
`StandardModularVa3K0Clause.hK0_of_fixedBoundary` (built on the primitive cube
root in `K₀`, the cyclotomic splitting, and geometric connectedness of every
component over `K₀`).

No caller-selected component, no caller-supplied geometric connectedness, and no
`IsIso` premise remain.  The `IsIso` used internally is the one at the
target/cover pair analysed in B.2, not one produced by the `.adjoint`
stipulation.

## Accounting

`Va3Lemma623SourceData` has 17 fields:
`E, C, I, A, K, Q, H, R, P, hrestrict, N, SFF, T, G, hp2, V, F`.

Supplied internally at the modular production index, after this round:

* `E` (trivial reflex-generated Galois base),
* `A` (healthy-base-change package, previous round),
* **`C` (new this round)**,
* `hrestrict`,
* `hp2`.

That is **5 / 17** on the repository's own convention (which counts `A`), i.e.
the requested `3 / 17 → 4 / 17` step *plus* the previously internalized `A`.
The producer with `C` internal is
`M1Production.fixedModularVa3SourceDataProducerExactC`; its remaining arguments
are `I, K, Q, H, R, P, N, SFF, T, G, V, F`.

## The exact `fixedModularTransferData` signature

It is **unchanged** by this round (no field of the transfer carrier was added,
removed or retyped):

```lean
noncomputable def fixedModularTransferData (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))
    (coverModel_proEtale :
      ProEtale.IsVasiuProEtaleCover
        (coverNormalizationMorphism
          (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)
          five_le_p
          (StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel p hp)
          (fixedModularBaseModel_isICM five_le_p hEP)))
    (coverModel_isICM :
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).IsIntegralCanonicalModel
        ModularCurveShimura.rationalGroup
        (modularCoverFiniteAdelicLevel p hp five_le_p)
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
        (coverNormalizationModel
          (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)
          five_le_p
          (StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel p hp)
          (fixedModularBaseModel_isICM five_le_p hEP))) :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)
```

## Exit criterion

Neither A nor B in their pure forms: the audit **splits**.  The target/cover
identification — the only one `C` uses — survives the audit (B.2), and `C` is now
an actual argument-free source field at the exact production index (Step D).
The adjoint identification is neither justified nor refuted here: it is recorded
as a stipulation, together with what it would take to settle it (B.3), the
precise structural obstruction to replacing it (Step C), and the exact list of
what depends on it.
