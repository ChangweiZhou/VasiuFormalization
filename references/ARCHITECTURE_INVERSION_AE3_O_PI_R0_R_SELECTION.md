# Architecture selection: `O` / `π` / `R₀` / `R` and the two closure theories

Round: Prompt 1 of the "Vasiu–Moonen next round after the source-exact R₀/R
audit".  **Selection and design only.  No public Lean code was migrated,
added or deleted in this round.**  Companion document:
`AE3_O_PI_LOCALIZATION_MATHLIB_AUDIT.md` (pinned-Mathlib probes and exact
signatures).

The primary text is now in the repository, so every statement labelled
`SOURCE_EXACT` below is a quotation from `Va3_src/Va3_2003.tex`.

--------------------------------------------------------------------------

## 0. The three constructions the project has fused

```text
(1) R₀[1/π]   — base of the source group H₀'          (§4.3.6(3))
(2) Frac(R₀)  — the field  k̃₀ (§4.3.6(3) auxiliary) and 𝒦₀ (§4.3.7(3))
(3) R[1/π]    — base of the pulled-back group H'      (§4.3.6(3))
```

The current public package has exactly one generic-fibre notion, `Frac(R)`,
which is none of the three: it is the §4.3.7(3) fraction-field mechanism applied
to a ring the source explicitly allows to be **reducible**.  This document fixes
the separation before any group is retyped.

### Source quotations

§4.3.4 (`SOURCE_EXACT`):

> Let $O$ be a discrete valuation ring, let $\pi$ be a uniformizer of it, and let
> $K$ be its field of fractions. …  Let $R$ be a faithfully flat integral ring
> over $O$.  A free $R$-module $M$ satisfying $M[\frac1\pi] = W\otimes_K R[\frac1\pi]$ …
> the Zariski closure of $H_{R[\frac1\pi]}$ in $GSp(M,\psi)$ is a reductive group
> scheme $H_R$ over $R$.

§4.3.6(3) (`SOURCE_EXACT`):

> Let $R$ be a noetherian, reduced, faithfully flat, local $O$-algebra.  Let $M$
> be a free $R$-module of finite rank.  Let $H'$ be a reductive subgroup of
> $GL(M)_{R[\frac1\pi]}$.  We assume there is a noetherian, integral, local
> $O$-subalgebra $R_0$ of $R$ such that $R$ is the strict henselization of $R_0$,
> $M$ is obtained by extension of scalars from a free $R_0$-module $M_0$ and $H'$
> is the pull back of a reductive subgroup $H'_0$ of $GL(M_0)_{R_0[\frac1\pi]}$.
> …  Let $\tilde k$ be the algebraic closure of the field of fractions $\tilde k_0$
> of $R_0$.
> Let $\{I_i \mid i\in\{1,\dots,r\}\}$ … be a set of ideals of $R$ which are
> intersections of prime ideals of $R$ of codimension 0.  We assume that
> $\cap_i I_i = 0$ and that the Zariski closure of $H'_{R/I_i[\frac1\pi]}$ in
> $GL(M\otimes R/I_i)$ is a reductive group $H'_i$ over $R/I_i$ …
> Let $R_{12}:=R/I_1+I_2$ and let $N$ be its ideal of nilpotent elements.  Let
> $n\in\mathbb N$ be such that $N^n=\{0\}$.

Proposition conclusion (`SOURCE_EXACT`):

> The Zariski closure of $H_0'$ in $GL(M_0)$ is a reductive group if moreover any
> one of the following three conditions hold …

Proof mechanism (`SOURCE_EXACT`, abridged):

> It is enough to show $H_R'$ is a reductive subgroup of $GL(M)$. …
> From now we forget about $R_0$ and $H_0'$ and just use $IND$ …  By induction we
> can assume $r=2$. …  Let $H''_R$ be a split reductive group over $R$ having
> $H'$ as its generic fibre. …  the amalgamated sum of $H'_1$ and $H'_2$ along
> $H'_{12}$ is a reductive group over $R$ which can be identified … with $H''_R$.
> We get a natural homomorphism $q\colon H''_R\to GL(M)$ factoring through $H'_R$.
> As $q$ is a closed embedding over $R/I_i$ we deduce that $q$ itself is a closed
> embedding.  So $H_R$ can be identified with $H'_R$.

§4.3.7(3) (`SOURCE_EXACT`):

> Let $R_0$ be an integral ring and let $M_{R_0}$ be a free $R_0$-module of finite
> rank.  Let $\mathcal K_0$ be the field of fractions of $R_0$ and let
> $G_{\mathcal K_0}$ be a subgroup of $GL(M\otimes\mathcal K_0)$.  It is not always
> true … that the Zariski closure $G_{R_0}$ of $G_{\mathcal K_0}$ in $GL(M_{R_0})$
> is a group subscheme … However, $G_{R_0}$ is a group subscheme … if it is a flat
> scheme over $R_0$.

Two independent observations follow immediately.

* §4.3.7(3) is a **general closure warning/criterion over an integral base**.
  It is what the project's `GenericFibreSubgroupData` /
  `FlatSchematicClosureTarget` genuinely models.  It is *not* the definition of
  the §4.3.6(3) generic fibre.
* In §4.3.6(3) the letter `R` is never a domain, so `Frac(R)` does not exist as
  a source object at all; every "generic" object there is a `π`-localization.

--------------------------------------------------------------------------

## 1. Before / after dependency diagram

### Before (current public package)

```text
                    ┌──────────────────────────────────────────┐
                    │ VasiuAE3ActualSourceData                 │
                    └──────────────────────────────────────────┘
   R₀ : domain, local, noeth
     │ strictHenselizationMap (+ henselian, sepClosed residue, isLocalHom)
     ▼
   R  : *IsDomain*, local, noeth            ← wrong: source R is only reduced
     │
     ├── K : Field, IsFractionRing R K      ← Frac(R): not a source object
     │      │
     │      ▼
     │   AmbientGroup.genericFibre K
     │      │
     │      ▼  genericIdeal : HopfIdeal K (…)
     │      │  genericIdealRadicality
     │      ▼
     │   closureInput : GenericFibreSubgroupData
     │      │
     │      ▼
     │   schematicClosureIdeal = contraction from Frac(R)   ← claimed "H_R'"
     │
     ├── M : free finite R-module            ← unrelated to any M₀
     ├── projector on End_R(M)
     ├── quotientIdeal : Index → Ideal R     ← inert, no ⋂ I_i = 0
     ├── LocalReductiveClosureGroup : Index → AffineGroupHopf R   ← wrong base
     ├── Overlap/Triple coordinate algebras over R                ← wrong base
     └── nilradical : Ideal R + exponent     ← wrong ring (should be R₁₂)

   O, π                       : ABSENT
   R₀[1/π], R[1/π]            : ABSENT
   H₀' over R₀[1/π]           : ABSENT
   H' as a constructed pullback: ABSENT
   M = M₀ ⊗ R                 : ABSENT
```

### After (selected target architecture)

```text
   Layer O    O : CommRing, IsDomain, IsDiscreteValuationRing
              π : O,  Irreducible π          (= uniformizer, Mathlib-exact)
              K_O : Frac(O)                  [§4.3.4 only; W, ψ layer]
                 │
   Layer R₀   R₀ : CommRing, IsDomain, IsLocalRing, IsNoetherianRing
              Algebra O R₀   (+ injectivity where source-faithful)
                 │                    localization
                 ├────────────────────────────────► R₀[1/π] := Localization.Away (algebraMap O R₀ π)
                 │                                        │
   Layer R    R : CommRing, IsLocalRing, IsNoetherianRing, IsReduced          │
              Algebra O R, Algebra R₀ R, IsScalarTower O R₀ R                 │
              Module.FaithfullyFlat O R                                       │
              StrictHenselianSourceExtension R₀ R  (data + consumed facts)    │
              NO IsDomain R.  NO IsFractionRing R _.                          │
                 │                    localization                            │ piLocMap (constructed)
                 ├────────────────────────────────► R[1/π] ◄──────────────────┘
                 │                                     │  square = IsLocalization.map_comp (theorem)
   Modules    M₀ : free finite R₀-module               │
              M  := R ⊗[R₀] M₀   (or M + MBaseChange ≃ₗ[R])
                                                       │
   Groups     H₀' : ClosedSubgroup of Ambient₀ over R₀[1/π]        (source datum)
              H'  := H₀'.baseChange (R[1/π])                        (construction)
                                                       │
   Components I : ComponentIdealFamily R Index, ⋂ I_i = ⊥, each I_i codim-0
              R/I_i  ──► (R/I_i)[1/π] ◄── R[1/π]      (constructed maps)
              H'_{(R/I_i)[1/π]} := H'.baseChange ((R/I_i)[1/π])     (construction)
              H_i' : ClosedSubgroup of Ambient over R/I_i           (Target-O closure)
                 │
   Overlap    R₁₂ = R/(I₁+I₂);  N := nilradical R₁₂;  R₁₂,red := R₁₂ ⧸ N
              N nilpotent : IsNoetherianRing.isNilpotent_nilradical (theorem)
              H_1'|_{R₁₂} = H_2'|_{R₁₂}     (constructed base changes; equality)
                 │
   Global     amalgamation over R  (existing FiniteAffineAmalgamDiagram machinery,
              which needs no domain hypothesis on its base)  →  H_R'
                 │
   Descent    reductivity of the closure of H₀' in GL(M₀) over R₀
              (faithfully-flat / strict-henselian descent: Target-O boundary)

   Separate library, unchanged mathematics, corrected labelling:
   §4.3.7(3)  A : integral domain, 𝒦₀ = Frac(A), G_{𝒦₀} ⊂ GL(M_A)
              GenericFibreLocalization / GenericFibreSubgroupData /
              FlatSchematicClosureTarget  ("IntegralFractionFieldClosure")
```

--------------------------------------------------------------------------

## 2. The four base layers (selected signatures)

### 2.1 Layer `O`

```lean
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
-- K_O : Frac(O), only where §4.3.4's (W, ψ) is in play
variable (K_O : Type u) [Field K_O] [Algebra O K_O] [IsFractionRing O K_O]
```

`Irreducible π` **is** Mathlib's uniformizer notion for a DVR
(`IsDiscreteValuationRing.irreducible_iff_uniformizer :
Irreducible ϖ ↔ maximalIdeal R = Ideal.span {ϖ}`); it is not a caller-selected
`Prop` field.  `IsDiscreteValuationRing` already entails `IsLocalRing` and
`IsPrincipalIdealRing`.

### 2.2 Layer `R₀`

```lean
variable (R₀ : Type u) [CommRing R₀] [IsDomain R₀] [IsLocalRing R₀] [IsNoetherianRing R₀]
variable [Algebra O R₀]
-- "O-subalgebra": Function.Injective (algebraMap O R₀)   [source-faithful]
abbrev R₀π := Localization.Away (algebraMap O R₀ π)
```

### 2.3 Layer `R`

```lean
variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsReduced R]
variable [Algebra O R] [Algebra R₀ R] [IsScalarTower O R₀ R]
variable [Module.FaithfullyFlat O R]
abbrev Rπ := Localization.Away (algebraMap O R π)
```

**Forbidden here**: `IsDomain R`, `IsFractionRing R _`, `[Field K] + Algebra R K
+ IsFractionRing R K` (which re-derives `IsDomain R`), and any `nilradical R`
datum.

### 2.4 Component / overlap layers

```text
R ⧸ I i                            -- componentBase   (existing)
Localization.Away (algebraMap O (R ⧸ I i) π)          -- (R/I_i)[1/π]
R ⧸ (I i ⊔ I j)                    -- overlapBase     (existing)
Localization.Away (algebraMap O (R ⧸ (I i ⊔ I j)) π)  -- (R/(I_i+I_j))[1/π]
(R ⧸ (I i ⊔ I j)) ⧸ nilradical _   -- R₁₂,red
```

All of `componentBase`, `overlapBase`, `tripleOverlapBase`,
`componentToOverlapLeft/Right`, `overlapToTriple*`, `ComponentIdealFamily`,
`IsCodimensionZeroComponentIdeal` already exist in
`RequestProject/Conditional/AE3QuotientBase.lean` and are to be **reused**, never
reimplemented.

--------------------------------------------------------------------------

## 3. Selected `π`-localization API

**Selected**: `Localization.Away (algebraMap O B π)` as the *construction*, with
`IsLocalization.Away (algebraMap O B π) S` available where a caller-supplied
model is unavoidable.  Rationale and full probe transcript: audit §2.

Canonical maps, all **constructed**, none caller-selected:

| map | construction | commuting square |
|---|---|---|
| `R₀ → R₀[1/π]` | `algebraMap R₀ (R₀[1/π])` | — |
| `R → R[1/π]` | `algebraMap R (R[1/π])` | — |
| `R₀[1/π] → R[1/π]` | `IsLocalization.map` along `algebraMap R₀ R` | `IsLocalization.map_comp` |
| `R/I_i → (R/I_i)[1/π]` | `algebraMap` | — |
| `R[1/π] → (R/I_i)[1/π]` | `IsLocalization.map` along `Ideal.Quotient.mk (I i)` | `IsLocalization.map_comp` |
| `R[1/π] → (R/(I_i+I_j))[1/π]` | ditto | ditto |

Each map carries a constructed `Algebra` instance (`RingHom.toAlgebra`) plus the
derived `IsScalarTower` (probe passed, audit §2.3), which is exactly what
`AffineGroupHopf.baseChange` consumes.

**Design rule for Prompts 2–7**: no structure field of the corrected package may
have the type of one of these maps.  If a map is needed, it is a `def`; if a
square is needed, it is a `theorem`.

--------------------------------------------------------------------------

## 4. The two closure theories, hard-separated

### A. `IntegralFractionFieldClosure` (keep, relabel)

```text
Concrete/GenericFibreLocalization.lean      (isLocalizedModule_mk, map_comap_eq,
                                             comap_map_eq_of_saturated,
                                             saturated_of_flat_quotient, …)
Open/FlatSchematicClosureTarget.lean        (GenericFibreSubgroupData, contractedIdeal,
                                             map_contractedIdeal_eq, ContractedClosureData,
                                             FlatClosureGroupData, unique_of_same_generic_fibre,
                                             ReductiveClosureTarget)
AffineGroupBaseChange.genericFibre / toGenericFibre
```

Mathematical content: over an integral noetherian base `A` with `𝒦 = Frac(A)`,
the schematic closure of a subgroup of `G_𝒦` is the contracted ideal
`O(G_A) ∩ J`; it has the prescribed generic fibre; it is a Hopf ideal — hence a
group subscheme — when the quotient is `A`-flat, and then it is unique.  That is
**precisely §4.3.7(3)** (existence-warning + flatness criterion), and it is
genuine, proved mathematics.  Nothing is to be deleted, weakened, or renamed
beyond documentation and namespacing.

Required corrections (Prompt 4): docstrings and namespace must state that this
is an *integral-domain fraction-field* mechanism modelling §4.3.7(3), and must
stop describing it as "the AE.3 generic fibre".

### B. `PiLocalizedAE3Closure` (new source-facing carrier)

Data begins with `H₀'` over `R₀[1/π]`, transported by construction:

```text
Ambient₀ : AffineGroupHopf (R₀[1/π])          -- GL(M₀)_{R₀[1/π]} (Target-O: GL constructor)
H₀'      : Ambient₀.ClosedSubgroup             -- source datum, reductive (Target-O predicate)
Ambient  := Ambient₀.baseChange (R[1/π])
H'       := H₀'.baseChange (R[1/π])            -- CONSTRUCTED, per "H' is the pull back of H₀'"
Ambient_i:= Ambient.baseChange ((R/I_i)[1/π])  -- or Ambient over R/I_i, see Prompt 6
H'_i,gen := H'.baseChange ((R/I_i)[1/π])       -- CONSTRUCTED
H_i'     : (ambient over R/I_i).ClosedSubgroup -- Zariski closure: Target-O, indexed by H'_i,gen
H_R'     : obtained by amalgamation over R     -- NOT by contraction from a fraction field
```

The global object `H_R'` is therefore produced by the existing amalgamation
machinery, which — decisive point — **does not require a domain base**:
`FiniteAffineAmalgamDiagram` and `LocalAffineGroupDescentData` carry no
`IsDomain`; only `AmalgamatedEmbeddingClosureData` does (it is where `K`,
`IsFractionRing`, `genericIdeal` and `contractedIdeal` live).  So the split in
Prompt 8 is along an already-existing seam.

--------------------------------------------------------------------------

## 5. The role of `Frac(R₀)`

The source uses `Frac(R₀)` exactly twice:

| use | where | needed by the public §4.3.6 package? |
|---|---|---|
| `k̃₀ = Frac(R₀)`, `k̃ = algebraic closure of k̃₀`; `ρ_{k̃}` on `M₀ ⊗_{R₀} k̃`; `s(Lie(H₀'_{k̃}), M₀ ⊗ k̃)` | §4.3.6(3), hypotheses i) and iii) and the `p`-Lie/`sl₂` steps | **only** for the `p`-Lie / numerical-range / splitting arguments |
| `𝒦₀ = Frac(R₀)`, `G_{𝒦₀}` | §4.3.7(3) | no — separate remark |

**Decision.**  `Frac(R₀)` is *not* carried by the corrected public AE.3 base
package.  It is placed in a separate **integral-source layer**
(`AE3IntegralSourceFibre`, working name) attached to `R₀`, holding
`k̃₀ = Frac(R₀)`, its algebraic closure `k̃`, and the `M₀ ⊗_{R₀} k̃`
representation, and consumed only by the `p`-Lie-recoverable-torus / numerical
range / `AUT^{ss}` interfaces.  `R₀[1/π]` and `Frac(R₀)` must never be
identified; an identification would be a theorem under extra hypotheses (e.g.
`R₀` a DVR with `π` generating its maximal ideal), not a definition, and the
source does not use one.

--------------------------------------------------------------------------

## 6. Classification of the current contraction fields

Classes: `KEEP_AS_GENERAL_4373_LIBRARY`, `MOVE_TO_R0_FRACTION_LAYER`,
`REPLACE_BY_PI_LOCALIZED_AE3_DATA`, `RETIRE_FROM_PUBLIC_AE3`.

| field / declaration | current type | classification | note |
|---|---|---|---|
| `VasiuAE3ActualSourceData.AmbientGroup` | `AffineGroupHopf R` | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | must be derived from an ambient over `R₀[1/π]` / carried over `R` and `R/I_i`; the source's ambient is `GL(M)`, itself a Target-O constructor gap |
| `VasiuAE3ActualSourceData.K`, `fieldK`, `algebraRK`, `fractionRingRK` | `Frac(R)` | `RETIRE_FROM_PUBLIC_AE3` | `Frac(R)` is not a source object; keeping it re-derives `IsDomain R` |
| `VasiuAE3ActualSourceData.domainR` | `IsDomain R` | `RETIRE_FROM_PUBLIC_AE3` | source `R` is reduced, not integral |
| `VasiuAE3ActualSourceData.genericIdeal` | `HopfIdeal K (AmbientGroup.genericFibre K).Coord` | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | replaced by `H₀'` over `R₀[1/π]` plus the constructed `H'` |
| `VasiuAE3ActualSourceData.genericIdealRadicality` | radicality over `Frac(R)` | `KEEP_AS_GENERAL_4373_LIBRARY` (see §7) | belongs to the fraction-field closure library; the §4.3.6 package has no source use for a radicality field over `R[1/π]` |
| `VasiuAE3ActualSourceData.closureInput` | `GenericFibreSubgroupData` | `RETIRE_FROM_PUBLIC_AE3` (library keeps the type) | the *type* stays as §4.3.7 library input; the *field of the public package* goes |
| `VasiuAE3ActualSourceData.schematicClosureIdeal` | contraction from `Frac(R)` | `RETIRE_FROM_PUBLIC_AE3` | the public `H_R'` must come from amalgamation |
| `map_schematicClosureIdeal`, `counit_eq_zero_of_mem_…`, `antipode_mem_…`, `genericFibreSubgroup_isReduced` | theorems | `KEEP_AS_GENERAL_4373_LIBRARY` | genuine theorems; restate them over the library's `GenericFibreSubgroupData`, not over the AE.3 package |
| `VasiuAE3ActualSourceData.nilradical`, `nilpotenceExponent`, `nilradical_nilpotent` | on `R` | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | must become `nilradical (R/(I₁+I₂))` with nilpotence **derived** from `IsNoetherianRing.isNilpotent_nilradical` |
| `VasiuAE3ActualSourceData.quotientIdeal` | `Index → Ideal R` | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | becomes a load-bearing `ComponentIdealFamily` with `⋂ I_i = ⊥` |
| `VasiuAE3ActualSourceData.M`, `finiteM`, `freeM` | free finite `R`-module | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | `M = M₀ ⊗_{R₀} R` |
| `LocalReductiveClosureGroup`, `LocalCoordinateAlgebra`, `Overlap*`, `Triple*` | over `R` | `REPLACE_BY_PI_LOCALIZED_AE3_DATA` | rebase to `R/I_i`, `R/(I_i+I_j)` |
| `AmalgamatedEmbeddingClosureData` (`K`, `fractionRingRK`, `genericIdeal`, `descendedFlat`, `amalgamatedGroup_eq_schematicClosure`) | integral base | `KEEP_AS_GENERAL_4373_LIBRARY` | genuine theorem: over an integral base, a flat amalgamated group **is** the schematic closure.  Must be split off from the §4.3.6 endpoint (Prompt 8) and must not masquerade as it |
| `AE3CorrectedReductiveClosure` third conjunct (`descendedIdeal = contractedIdeal`) | endpoint | `KEEP_AS_GENERAL_4373_LIBRARY`, demoted | remains true and proved, but is a §4.3.7-style auxiliary statement about an integral base, not the §4.3.6 conclusion |
| `strictHenselizationMap` + `henselianR` + `residueField_sepClosed` + `strictHenselization_isLocalHom` | data + Mathlib facts | keep, extend | see §7 |
| `AE3IntegralSourceFibre` (`k̃₀ = Frac(R₀)`, `k̃`, `M₀ ⊗ k̃`) | new | `MOVE_TO_R0_FRACTION_LAYER` | consumed only by the `p`-Lie / numerical-range / `AUT^{ss}` interfaces |

**Preferred outcome, achieved by this classification**: the public §4.3.6 source
package no longer defines `H_R'` as a contraction from `Frac(R)`.

--------------------------------------------------------------------------

## 7. `GenericIdealRadicalityHypothesis` and the strict-henselization boundary

### 7.1 Radicality

`GenericIdealRadicalityHypothesis` is indexed by a *field-level* generic fibre
(`ambient.genericFibre K`, `K = Frac(R)`) and is consumed by
`genericFibreSubgroup_isReduced`.  Its content ("reductive ⇒ smooth ⇒ reduced ⇒
radical") is a statement about a group over a **field**.  Over `R[1/π]` there is
no field and the source draws no such consequence.

**Decision**: it belongs to the standalone §4.3.7 fraction-field closure library
(and, where a field-level statement about `H₀'_{k̃}` is genuinely used, to the
`Frac(R₀)`/`k̃` auxiliary layer of §5).  It is **not** to be replaced by a
manufactured radicality field over `R[1/π]`.

### 7.2 Strict henselization

Mathlib has no strict henselization (audit §5.1: full-tree search, no match).
Selected source-facing structure (working name
`StrictHenselianSourceExtension R₀ R`), carrying:

```text
map            : R₀ →+* R          (the actual O-subalgebra inclusion R₀ ⊆ R)
map_injective  : Function.Injective map
isLocalHom     : IsLocalHom map
henselian      : HenselianLocalRing R
sepClosed      : IsSepClosed (IsLocalRing.ResidueField R)
faithfullyFlat : Module.FaithfullyFlat R₀ R           [standard; source-used in the descent]
provenance     : String  -- explicit disclosure: "R is the strict henselization of R₀
                         --  (Vasiu §4.3.6(3)); pinned Mathlib has no strict-henselization
                         --  construction or universal property, so the object and the map
                         --  are data and only the listed consequences are available."
```

with the compatibility `IsScalarTower O R₀ R` and `algebraMap R₀ R = map`.
No caller-selectable predicate named `IsStrictHenselization` is introduced.
Additional source-consumed consequences (each `R/I_i` again strictly henselian,
hence `H_i'` split) stay explicitly named Target-O interfaces, indexed by the
actual quotient rings.

Status: **Target-O external construction boundary** (unchanged, but now with
every consumed consequence named and typed).

--------------------------------------------------------------------------

## 8. Risks this architecture is designed to block

| collapse risk | blocking device |
|---|---|
| `π`-localization silently becoming a fraction field | `R` never gets `IsDomain`/`IsFractionRing`; regression guard in Prompt 2; anti-collapse example on a localized `k[x,y]/(xy)` |
| `R₀[1/π]` identified with `Frac(R₀)` | separate layer (§5); identification only ever as a theorem under extra hypotheses |
| `H'` chosen independently of `H₀'` | `H' := H₀'.baseChange (R[1/π])` is a `def`, not a field |
| component generic groups chosen independently | `H'.baseChange ((R/I_i)[1/π])`, a `def` |
| local groups living over `R` | `H_i'` typed as a closed subgroup of the ambient over `R/I_i` |
| pairwise groups living over `R` | overlap objects typed over `R/(I_i+I_j)` |
| `nilradical R` | replaced by `nilradical (R/(I₁+I₂))`, nilpotence derived |
| §4.3.7(3) mislabelled as §4.3.6 AE.3 | namespace/doc separation (§4) + demoted endpoint (§6) |
| strict henselization as a bare name | consumed consequences enumerated (§7.2) |

--------------------------------------------------------------------------

## 9. Serialized implementation order

The following is the exact order in which the remaining prompts should be run;
each item lists its entry condition and its acceptance test.

1. **Prompt 2 — `O`/`π` spine.**
   New file(s) under `RequestProject/Concrete/` (working name
   `PiLocalizedBase.lean`): `O`, `π` with `Irreducible π`, `R₀`, `R`, the four
   `π`-localizations, `piLocMap`, `piLocMap_comp`, the component maps, the
   scalar towers, and a reduced non-domain anti-collapse example.
   *Accept*: builds; no `IsDomain R`/`IsFractionRing R` anywhere in the new
   layer; regression guard added; gates clean.

2. **Prompt 3 — `M₀ → M`.**  `M₀` free finite over `R₀`; `M := R ⊗[R₀] M₀`
   (freeness/finiteness derived) or `M` plus an actual `≃ₗ[R]`; `M₀[1/π]`,
   `M[1/π]`; projector transport audit.
   *Accept*: no decorative scalar-extension proposition; builds; gates clean.

3. **Prompt 4 — deconflation.**  Relabel the §4.3.7 library; retire
   `K`/`genericIdeal`/`closureInput`/`schematicClosureIdeal` from the public
   package; move radicality; status ledger for the demoted endpoint.
   *Accept*: `Frac(R)` no longer reachable from the public AE.3 package; the
   library still builds and keeps every theorem.

4. **Prompt 5 — `H₀'` over `R₀[1/π]`, `H'` by construction.**
   *Accept*: `H'` is a `def`, not a field; ambient over `R[1/π]` derived by base
   change; projector interfaces retyped against localized objects.

5. **Prompt 6 — components.**  Load-bearing `ComponentIdealFamily` with
   `⋂ I_i = ⊥`; `H'` base-changed to `(R/I_i)[1/π]`; `H_i'` over `R/I_i`;
   coordinate algebras rebased.

6. **Prompt 7 — overlap and nilradical.**  Both pullbacks to `R₁₂`; `N`, `R₁₂,red`;
   nilpotence derived from `IsNoetherianRing.isNilpotent_nilradical`;
   reduced-equality first step separated from equality over `R₁₂`;
   thickening interfaces over `R₁₂ → R₁₂,red`.

7. **Prompt 8 — global endpoint.**  Split `AmalgamatedEmbeddingClosureData` off
   as the §4.3.7 auxiliary; rebuild the public `H_R'` from IND + `r = 2` +
   amalgamation + componentwise closed embedding; encode the final descent to
   `R₀` as an explicitly named faithfully-flat/strict-henselian boundary.

8. **Prompt 9 — hostile audit and roadmap reset.**

Governance after each implementation prompt (2–8):

```bash
./scripts/run_semantic_gates.sh
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log
lake build
```

with 0 gate errors, 0 gate warnings, no panic, and no new
`sorry`/`admit`/custom axiom/`unsafe`/`implemented_by`.

--------------------------------------------------------------------------

## 10. Status after this round

```text
No public Lean migration performed.  Selection recorded.
Target H remains closed.  Target O remains open.  Target M remains open.
```
