# Finite étale torsor quotient completion — report

Scope: finite-level arithmetic-scheme geometry only (the affine and global finite-group quotient
layer, its étaleness and its universal property).  No file of the reductive-group / Shimura-data
/ reflex-field / Hodge-cover cluster, and no file of the preabelian source package, was touched.

Everything below is `sorry`-free and compiles under the pinned toolchain; the principal new
theorems verify with only `propext`, `Classical.choice`, `Quot.sound`.

## New modules

| file | contents |
|---|---|
| `RequestProject/Concrete/FpqcFiniteGroupTorsor.lean` | the strengthened torsor carrier `IsFpqcFiniteGroupTorsor`, unconditional étaleness, the torsor equivalence `X ×_Y X ≅ Γ × X`, the cocycle equality, and the full quotient universal property by fpqc descent |
| `RequestProject/Concrete/FpqcFiniteEtaleTransition.lean` | finite étale affine quotient, quotient in stages, the finite étale property of the level transitions `𝓜/H₂ → 𝓜/H₁`, and the Scheme-4 adapters |
| `RequestProject/Concrete/GlobalFpqcTorsorQuotient.lean` | the global (nonaffine) fpqc torsor datum `IsGlobalFpqcTorsor` and the global quotient theorem; the affine quotient is shown to be an instance |
| `RequestProject/Concrete/FpqcFiniteGroupTorsorExamples.lean` | negative tests for the strengthened notion, plus nonvacuity witnesses |

## 1. Source-specific torsor notion

The pre-existing `IsFiniteGroupTorsor R A Γ` (bijectivity of `A ⊗_R A → ∏_Γ A`) was **left
unchanged**; nothing that depended on it was silently strengthened.  The geometric notion is a
new, separate carrier:

```
structure IsFpqcFiniteGroupTorsor : Prop where
  torsor          : IsFiniteGroupTorsor R A Γ
  faithfullyFlat  : Module.FaithfullyFlat R A
```

* `IsFiniteGroupTorsor` = Hopf–Galois / canonical-map condition.
* `IsFpqcFiniteGroupTorsor` = actual finite constant-group torsor (fpqc cover).

Projection theorem: `IsFpqcFiniteGroupTorsor.isFiniteGroupTorsor` (and `.flat`).

That the strengthening is genuine is proved, not asserted:
`Examples.not_faithfullyFlat_of_isFiniteGroupTorsor` refutes the implication
`IsFiniteGroupTorsor R A Γ → Module.FaithfullyFlat R A`, with the witness `ℤ → ZMod 2` and the
trivial group (canonical map bijective, structure map not injective).  A second witness is the
zero ring (`Examples.isFiniteGroupTorsor_zeroRing`,
`Examples.not_isFpqcFiniteGroupTorsor_zeroRing`).

## 2. Before / after table for the three named boundaries

| statement | before | after |
|---|---|---|
| `TorsorIsFormallySmooth` | assumed by `etale_of_isFiniteGroupTorsor`, `finite_etale_quotientProj`, `etale_transitionMap_of_torsor` — i.e. by every étaleness statement on the finite-level path | **eliminated from the Vasiu path.**  For `IsFpqcFiniteGroupTorsor` + finite presentation, formal smoothness and étaleness are theorems (`formallySmooth_of_isFpqcFiniteGroupTorsor`, `etale_of_isFpqcFiniteGroupTorsor`), via the already-proved `formallyUnramified_of_isFiniteGroupTorsor` and Mathlib's `Algebra.Etale.of_formallyUnramified_of_flat` (Stacks 08WD).  The old `def` is retained and marked **superseded** in its docstring; it is used only by the three legacy statements above, which quantify over the weaker canonical-map condition. |
| `AffineQuotientIsCategoricalInSchemes` | assumed by `affineFiniteLevelQuotient` and `transitionFiniteLevelQuotient`, i.e. needed to turn the affine-target quotient into a Scheme-4 `FiniteLevelQuotient` | **superseded on the Vasiu path.**  `isFiniteLevelQuotient_quotientProj_of_fpqc` proves the full `IsFiniteLevelQuotient` (all scheme targets) for an fpqc torsor, using the torsor equivalence `Spec A ×_{Spec A^Γ} Spec A ≅ Γ × Spec A` to get the cocycle condition and then Scheme 7's `FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target`.  New boundary-free adapters `fpqcFiniteLevelQuotient`, `fpqcTransitionFiniteLevelQuotient` replace the old ones.  The old `def` is retained, marked superseded, and is still meaningful only for **nonfree** actions. |
| `StableAffineCoverQuotientGluingTheorem` | one statement bundling (i) the construction of the global quotient scheme from a `Γ`-stable affine cover and (ii) its global universal property | **one precise remaining boundary, narrowed to (i).**  Half (ii) is now a theorem: `isFiniteLevelQuotient_of_isGlobalFpqcTorsor` shows that *any* morphism `π : M ⟶ Q` of arbitrary schemes which is affine, flat, surjective, `H`-invariant and has jointly epimorphic graph sections is the quotient `M/H` against all scheme targets.  So no universal property has to be assumed globally; what is still not constructed is the glued quotient scheme itself.  The docstring of the old statement records this narrowing. |

### Precise form of the one remaining boundary

> Given a finite group acting on a scheme `M` with an `H`-stable affine open cover, construct a
> scheme `Q` and a morphism `π : M ⟶ Q` restricting to the invariant-ring quotient on each
> chart.

Everything that follows from such a `π` in the free case is proved: if `π` is an fpqc torsor
(affine + flat + surjective + jointly epimorphic graphs) then it is a categorical quotient of
schemes (`isFiniteLevelQuotient_of_isGlobalFpqcTorsor`), and in the affine case the fpqc torsor
datum itself is proved from the ring-level torsor condition
(`isGlobalFpqcTorsor_quotientProj`).  The missing ingredients for the construction are the
standard ones absent from pinned Mathlib: invariants commute with localization at a `Γ`-stable
basic open (norm trick), hence quotients of `Γ`-stable affine opens glue as open immersions.
No `Prop`-level placeholder was introduced for those; the old statement remains as the single
recorded boundary.

## 3. Quotient universal property via fpqc descent

`isFiniteLevelQuotient_quotientProj_of_fpqc` (affine) and
`isFiniteLevelQuotient_of_isGlobalFpqcTorsor` (global).  Ingredients actually proved:

* `hom_ext_of_isFiniteGroupTorsor` — the graph sections `Spec A ⟶ Spec (A ⊗_{A^Γ} A)` are
  jointly epimorphic, because the canonical map identifies `A ⊗_{A^Γ} A` with `∏_Γ A` and
  `Spec (∏_Γ A) = ∐_Γ Spec A` for finite `Γ` (Mathlib's `sigmaSpec`, iso for finite index).
* `cocycle_of_isFiniteGroupTorsor` — `Γ`-invariance of `g : Spec A ⟶ Z` (arbitrary `Z`) gives
  `pr₁ ≫ g = pr₂ ≫ g`, since the two projections become the identity and the action of `γ` on
  the `γ`-component.
* Flatness and surjectivity of `Spec A ⟶ Spec A^Γ` from `Module.FaithfullyFlat`
  (`flat_quotientProj_of_fpqc`, `surjective_quotientProj_of_fpqc`).

## 4. Quotient in stages

Reusing Scheme 6's `A^Γ ≅ (A^N)^{Γ/N}` (`deckInvariantEquiv`, `transitionMap_eq`):

* `isFiniteLevelQuotient_transitionMap_of_fpqc` — the transition is the quotient by the finite
  deck group against all scheme targets (via a new `IsFiniteLevelQuotient.comp_iso`);
* `etale_transitionMap_of_fpqc`, `finite_etale_stages_of_fpqc` — both stages
  `Spec A → Spec A^N → Spec A^Γ` are finite and étale and compose to the full projection;
* `finite_etale_levelTransition_of_fpqc` — the transition `𝓜/H₂ → 𝓜/H₁` for `H₂ ≤ H₁` is
  finite, étale and a quotient, stated with Mathlib's `AlgebraicGeometry.IsFinite` and
  `AlgebraicGeometry.Etale`.  No external `EtaleTransition` predicate is used anywhere.

## 5. Source-path adapters

`fpqcFiniteLevelQuotient` and `fpqcTransitionFiniteLevelQuotient` build
`VasiuICM.FiniteLevel.FiniteLevelQuotient` carriers from fpqc torsor data alone;
`fpqcFiniteLevelQuotient_finite_etale` adds finiteness and étaleness of the projection, and
`fpqcFiniteLevelQuotient_structMor` identifies the derived structure morphism with the
constructed one.  `RequestProject/Conditional/FiniteLevelIntegralModels.lean` was not modified.

## 6. Negative tests and nonvacuity

Retained: the Scheme-6 nonfree examples (`not_isFiniteGroupTorsor_negEps`,
`not_isFiniteGroupTorsor_trivial_swapGroup`, dual numbers, swap of `ℚ × ℚ`).

Added:

* `not_faithfullyFlat_of_isFiniteGroupTorsor`, `not_isFpqcFiniteGroupTorsor_zmod_two`,
  `not_isFpqcFiniteGroupTorsor_zeroRing` — the canonical-map condition must not be treated as
  faithful flatness;
* `fpqc_hypothesis_load_bearing` — dropping surjectivity from the fpqc datum destroys
  general-target descent (the flat, non-surjective cover `Spec 0 ⟶ Spec ℤ`), so the fpqc half of
  the hypothesis is genuinely used;
* `isFpqcFreeQuotientAction_punit`, `isFiniteLevelQuotient_punit`, `isGlobalFpqcTorsor_punit` —
  nonvacuity: the strengthened torsor condition and both quotient theorems have actual
  witnesses.

## 7. Audit performed

Focused only: builds of the four new modules and of the Scheme-6/7 adapters and consumers
(`FiniteGroupQuotientTorsor`, `FiniteGroupQuotientTransition`, `FiniteGroupQuotientExamples`,
`FiniteLevelAffineQuotientAdapter`, `FpqcMorphismDescentGeneral`,
`ICMExtensionPropertyBaseChange`); `git diff --check`; a forbidden-construct scan
(`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`) over the changed files;
and `#print axioms` on the principal new theorems.  No GateReport, no full build,
no semantic-gate run.
