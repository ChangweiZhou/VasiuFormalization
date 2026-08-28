# The `M₀ → M` module layer of Vasiu §4.3.6(3) — implementation report

Round: the "`M₀ → M`" item of the serialized implementation order in
`ARCHITECTURE_INVERSION_AE3_O_PI_R0_R_SELECTION.md` §9 (the step following the
`O`/`π` base spine of `AE3_O_PI_LOCALIZATION_IMPLEMENTATION_REPORT.md`).

New module: `RequestProject/Conditional/AE3ModuleBase.lean`
(namespace `VasiuICM.ModuleBase`), built on
`RequestProject/Conditional/AE3PiLocalizationBase.lean` and
`RequestProject/Conditional/AE3QuotientBase.lean`.

No `sorry`, no `admit`, no `axiom`, no `unsafe`, no `implemented_by`, no new
suppression.  No affine group was migrated, no field of the public
corrected-AE.3 package was retyped, and no Moonen/Vasiu endpoint was
strengthened.

--------------------------------------------------------------------------

## 1. The source sentences implemented

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*,
§4.3.6 3), verbatim:

> Let `M` be a free `R`-module of finite rank. […] `M` is obtained by extension
> of scalars from a free `R₀`-module `M₀` and `H′` is the pull back of a
> reductive subgroup `H′₀` of `GL(M₀)_{R₀[1/π]}`.  We also assume the existence
> of a projector `Π` of `End(M)` having the properties: — its image `Lie` is
> such that `Lie[1/π] = Lie(H′)`; — as a projector of `End(M[1/π])` it is fixed
> by `H′`.  So we have a direct sum decomposition `End(M) = Lie ⊕ Ker(Π)`
> preserved after inverting `π` by the action of `H′` on `End(M[1/π])`.

and, later in the same item, the component ambients `GL(M ⊗ R/I_i)` and the
overlap module `M ⊗_R R₁₂`, `R₁₂ = R/(I₁+I₂)`.

--------------------------------------------------------------------------

## 2. Classification of the new declarations

| declaration | class | note |
| --- | --- | --- |
| `extendedModule R₀ R M₀ = R ⊗[R₀] M₀` | **concrete construction** | the source's `M`; not an opaque module with a proposition attached |
| `free_extendedModule`, `finite_extendedModule`, `finrank_extendedModule`, `extendedBasis` | **derived** | "free of finite rank" for `M` is *deduced* from `M₀`, with the rank preserved and a basis transported |
| `toExtendedModule`, `toExtendedModule_injective` | **construction + theorem** | `M₀ → M`; injective when `R` is faithfully flat over `R₀`, i.e. `M₀ ⊆ M` |
| `ScalarExtensionPresentation` | **data (one field)** | for a pre-given `M`, the source phrase is recorded as an actual `R ⊗[R₀] M₀ ≃ₗ[R] M`, and freeness, finiteness, rank and bases are transported through it |
| `piLocalizedModule O π B N` | **concrete construction** | `M[1/π]`, `M₀[1/π]`: base change along `B → B[1/π]` of the base spine |
| `free_piLocalizedModule`, `finite_piLocalizedModule`, `finrank_piLocalizedModule` | **derived** | rank preservation needs only that the localization is nonzero |
| `piLocalizedExtendedModuleEquiv`, `baseChangePiLocalizedModuleEquiv`, `piLocalizedModuleFromR0Equiv` | **constructed isomorphisms** | `M[1/π] ≃ R[1/π] ⊗_{R₀} M₀ ≃ R[1/π] ⊗_{R₀[1/π]} M₀[1/π]`; the module-level content of "`H′` is the pull back of `H′₀`" |
| `componentModule`, `overlapModule` and their free/finite theorems | **concrete constructions + derived** | `M ⊗_R R/I_i`, `M ⊗_R R/(I_i+I_j)` over the quotient bases of `AE3QuotientBase.lean` |
| `componentModuleEquiv`, `overlapModuleEquiv` | **constructed isomorphisms** | the component and overlap modules are again base changes of `M₀` |
| `projectorImage`, `endDecomposition`, `projector_apply_of_mem_image` | **construction + theorems** | `Lie := Im(Π)`; `End(M) = Lie ⊕ Ker(Π)` is *proved* from idempotence, not assumed |
| `isIdempotentElem_baseChange`, `endDecomposition_baseChange`, `baseChange_apply_tmul` | **theorems** | projector transport: idempotence and the splitting survive every base change of §4.3.6(3) — `R[1/π]`, `R/I_i`, `R/(I_i+I_j)` — and the transported projector is `LinearMap.baseChange`, never a new datum |

### Not formalized here, and why

| source item | status |
| --- | --- |
| `GL(M)`, `GL(M₀)_{R₀[1/π]}`, `H′`, `H′₀` | **Target-O gap**: no affine-group constructor for `GL` of a free module exists in pinned Mathlib or in this project (`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` §4).  Nothing about groups is asserted in this module. |
| `Lie[1/π] = Lie(H′)` and "`Π` is fixed by `H′`" | group-theoretic; blocked by the same gap.  Only the module-side half (the projector, its image, the splitting and its transport) is formalized, and the docstrings say so. |
| `k̃₀ = Frac(R₀)`, `k̃`, `M₀ ⊗_{R₀} k̃` | belongs to the separate integral-source layer of the architecture selection (§5 there); deliberately **not** in this module, so that `R₀[1/π]` is never conflated with `Frac(R₀)`. |
| the public corrected-AE.3 package | **not repaired**.  Its `Frac(R)` fields are still present (`GLOBAL_SOURCE_TYPE_CENSUS.md` §10.2); no field of it was retyped this round. |

--------------------------------------------------------------------------

## 3. The "no decorative scalar-extension proposition" requirement

The acceptance test for this step forbids recording "`M` is obtained by
extension of scalars from `M₀`" as a bare proposition.  Two shapes are used
instead:

1. `M` **is** `R ⊗[R₀] M₀` (`extendedModule`) — the default;
2. for a pre-given `M`, `ScalarExtensionPresentation R₀ R M₀ M` carries a single
   field, the actual isomorphism `R ⊗[R₀] M₀ ≃ₗ[R] M`.

Every consequence used downstream (`Module.Free`, `Module.Finite`,
`Module.finrank`, a basis) is derived through the isomorphism, so the datum is
load-bearing: a `Prop`-valued variant could not produce any of them.

--------------------------------------------------------------------------

## 4. Regression guard

A module-layer guard was added to `RequestProject/Audit/GateTests.lean`.  The
build fails if

* any of the 22 pinned declarations of the layer disappears;
* `extendedModule` stops being an actual tensor product, or `piLocalizedModule`
  stops being a base change along `PiLocalization O π ·`;
* `ScalarExtensionPresentation` acquires further fields, or its `equiv` field
  becomes a proposition or stops being a `LinearEquiv`;
* any of the five comparison isomorphisms stops being a construction;
* any declaration of the layer mentions `IsFractionRing`, or is stated through
  `AffineGroupHopf.genericFibre` / `toGenericFibre`.

The guard is not a no-op.  It was exercised against three deliberately wrong
fixtures, each of which produced the corresponding failure and was then
reverted:

| fixture | reported failure |
| --- | --- |
| a second field `dummy : Unit` on `ScalarExtensionPresentation` | "the fields of `ScalarExtensionPresentation` changed to [equiv, dummy]" |
| a theorem with an `[IsFractionRing R K]` hypothesis added to the layer | "`…fixture_fraction` mentions `IsFractionRing`" |
| `projectorImage` renamed away | "`VasiuICM.ModuleBase.projectorImage` is missing" |

A fourth attempt (turning `equiv` into `Nonempty (… ≃ₗ …)` inside a
`Prop`-valued structure) does not even elaborate: the four transport theorems
`ScalarExtensionPresentation.free/finite/finrank/basis` fail immediately, which
is the strongest possible evidence that the datum is load-bearing rather than
decorative.

--------------------------------------------------------------------------

## 5. Verification

* `lake build RequestProject.Conditional.AE3ModuleBase` — success, no warning
  from the new module;
* `lake build RequestProject.Audit.GateTests` — success, module-layer guard
  logs its pass message;
* full `lake build` — success;
* `./scripts/run_semantic_gates.sh` — gates PASS, regression expectations met,
  0 violations;
* panic scan over `AUDIT/build.log` — empty.

`RequestProject/MinimalCore.lean` and `ARISTOTLE_SUMMARY.md` were not modified.
Target H remains closed; Target O and Target M remain open.
