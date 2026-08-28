# The flat schematic closure of a generic-fibre subgroup — exact open target

Lean file: `RequestProject/Open/FlatSchematicClosureTarget.lean`.

This document accompanies step 4 of the current round.  Its purpose is to
replace the vague public placeholder

```text
SchematicClosure : Set AmbientGL
```

by an *exact mathematical theorem statement*, expressed in the new
Hopf-ideal/closed-subgroup language, **without pretending it is proved**.  No
public migration is performed: the Claim 5.9.2 blueprint is untouched.

---

## 1. Source setting

The base assumptions are Vasiu, `arXiv-math0307098v1`, §4.3.6 3) and §4.3.7
3)–5').  They are **not** "an arbitrary domain":

```text
O                a DVR;
R                a noetherian reduced faithfully flat local O-algebra;
R_0              a noetherian integral local O-subalgebra with R = R_0^sh
                 (so R may be taken strictly henselian local);
also in play     quotients R/I_i by intersections of codimension-zero primes,
                 and completions of such rings.
```

These rings may have dimension `> 1`, so no Prüfer/PID/DVR hypothesis is
available on the base over which the closure is formed.

Verbatim from §4.3.7, Remark 3):

> Let $R_0$ be an integral ring and let $M_{R_0}$ be a free $R_0$-module of
> finite rank.  Let $\mathcal K_0$ be the field of fractions of $R_0$ and let
> $G_{\mathcal K_0}$ be a subgroup of $GL(M\otimes\mathcal K_0)$.  It is not
> always true (cf. [BT, 3.2.15]) that the Zariski closure $G_{R_0}$ of
> $G_{\mathcal K_0}$ in $GL(M_{R_0})$ is a group subscheme of $GL(M_{R_0})$.
> However, $G_{R_0}$ is a group subscheme of $GL(M_{R_0})$ if it is a flat
> scheme over $R_0$.

and, in the same remark:

> To show that $H_R$ is a reductive group scheme over $R$, we need to check two
> things:
>
> a) that $H_R$ is flat over $R$ (and so a group subscheme of $GSp(M,\psi)$);
>
> b) that the fibres of $H_R$ over $\mathrm{Spec}(R)$ are reductive groups (over
> fields).
>
> Simple arguments at the level of tangent spaces and of reduction to the case
> $R$ noetherian, show that a) follows from b).

Compressed:

```text
The Zariski closure need not be a group subscheme.
If it is flat, it is a group subscheme.
To prove it reductive one must establish flatness and reductivity of fibres.
```

## 2. The generic-fibre input, formalized

```lean
structure GenericFibreSubgroupData where
  R : Type u                      -- integral noetherian base
  K : Type u                      -- its fraction field
  ambient : AffineGroupHopf.{u,v} R
  genericIdeal : HopfIdeal K (ambient.genericFibre K).Coord   -- J
```

with `[IsDomain R] [IsNoetherianRing R] [Field K] [IsFractionRing R K]` as
instance fields.

**Retyped.**  The datum used to carry, in addition, a caller-supplied coordinate
algebra `genericCoord : Type v`, a comparison map `toGeneric`, and the two
compatibilities `counit_toGeneric` / `antipode_toGeneric`.  All four are gone.
`O(G_K)` is now the actual base change `K ⊗[R] O(G_R)` produced by
`AffineGroupHopf.genericFibre` in
`RequestProject/Concrete/AffineGroupBaseChange.lean`, and

```text
GenericFibreSubgroupData.genericGroup      = ambient.genericFibre K
GenericFibreSubgroupData.toGeneric         = ambient.toGenericFibre K
GenericFibreSubgroupData.counit_toGeneric  -- theorem
GenericFibreSubgroupData.antipode_toGeneric -- theorem
```

are all derived.  See `FLAT_SCHEMATIC_CLOSURE_TARGET_RETYPE_REPORT.md`.

The generic-fibre subgroup is represented **only** by the Hopf ideal `J` of
`O(G_K)`.  It is deliberately *not* contracted into a `HopfIdeal` over `R`.

The datum type is inhabited (`trivialGenericFibreData`: the trivial affine group
`Spec R` with *constructed* generic fibre `Spec (K ⊗[R] R)` and `J = ⊥`), so the
targets below are not statements about an empty class of inputs; the first two
layers are inhabited too (`trivialContractedClosureData`,
`trivialFlatClosureGroupData`).  A source-faithful instance — a
reductive subgroup of `GL` over one of the bases of §1 — is itself open work.

## 3. What is proved unconditionally about the contraction

`I := contractedIdeal := Ideal.comap toGeneric J` and
`closureQuotient := O(G_R) ⧸ I`.

| statement | Lean name | input needed |
| --- | --- | --- |
| `I` is an ordinary ideal | `contractedIdeal` (by construction) | none |
| `I·O(G_K) ⊆ J` | `map_contractedIdeal_le` | none |
| `ε(I) = 0` | `counit_eq_zero_of_mem_contractedIdeal` | injectivity of `R → K` only |
| `S(I) ⊆ I` | `antipode_mem_contractedIdeal` | naturality of the antipode only |
| `r ≠ 0 → (r·a ∈ I ↔ a ∈ I)`, i.e. `O(G_R)/I` is `R`-torsion-free | `smul_mem_contractedIdeal_iff` | `K` a field |
| `O(G_R)/I ↪ O(G_K)/J` | `closureQuotientMap_injective` | none |

**The counit and antipode conditions contract formally; the comultiplication
condition does not.**  This is exactly the split recorded in
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md` §4.

Torsion-freeness is proved here precisely so that it is on record as *not*
being flatness.  Torsion-free ⇒ flat holds over a Prüfer domain (in particular
a PID or a DVR); it fails over the general noetherian bases of §1.

`I` is given **no** `HopfIdeal` structure anywhere in the file.

## 4. The exact missing theorems

The former monolithic `FlatSchematicClosureTarget` has been split into three
structures whose dependency direction is visible:

```lean
structure ContractedClosureData (D : GenericFibreSubgroupData) : Prop where
  closure_comul_stable : ∀ a ∈ D.contractedIdeal,
                           Δ_R a ∈ idealTensorSum D.R D.contractedIdeal

structure FlatClosureGroupData (D) : Prop extends ContractedClosureData D where
  closure_flat : Module.Flat D.R D.closureQuotient

structure ReductiveClosureTarget (D)
    (IsReductiveAffineGroup :
       ∀ {k : Type u}, [Field k] → AffineGroupHopf.{u, max u v} k → Prop) : Prop
    extends FlatClosureGroupData D where
  closure_fibre_reductive : ∀ (m : Ideal D.R) [m.IsMaximal],
      IsReductiveAffineGroup (closureGroup.baseChange (D.R ⧸ m))
```

Every field is indexed by the actual objects: the base ring `D.R`, the ambient
affine group `D.ambient`, the generic Hopf ideal `D.genericIdeal`, the
contracted ideal `D.contractedIdeal` and the quotient algebra
`D.closureQuotient`.  None is a bare detached proposition.

Status of the seven conditions that used to be fields:

| condition | status |
| --- | --- |
| `closure_counit_stable` | **proved** (`counit_eq_zero_of_mem_contractedIdeal`), no longer a field |
| `closure_antipode_stable` | **proved** (`antipode_mem_contractedIdeal`), no longer a field |
| `closure_generic_fibre` | **proved** (`map_contractedIdeal_eq`), no longer a field |
| `closure_minimal` | **proved** (`eq_contractedIdeal_of_flat`, `FlatClosureGroupData.unique_of_same_generic_fibre`), no longer a field |
| `closure_comul_stable` | **open** — needs the denominator-saturation/exactness input |
| `closure_flat` | **open** — Vasiu's separate requirement |
| `closure_fibre_reductive` | **open**, and still an external predicate — but now source-typed |

`closure_generic_fibre` and `closure_minimal` became theorems because the
generic fibre is now the actual base change: `K ⊗[R] A` is the localization of
the `R`-module `A` at the nonzero divisors, so extension–contraction and
saturation are ordinary localization algebra.  Both are proved in
`RequestProject/Concrete/GenericFibreLocalization.lean`.

`IsReductiveAffineGroup` is an *explicit parameter*, disclosed both in the
module docstring and here, because the project has **no** definition of a
reductive group scheme.  Supplying that definition is a prerequisite of this
target, not something the target may quietly assume.  What changed is its type:
it now consumes an actual `AffineGroupHopf (R ⧸ m)` — the base change of the
actual closure affine group to the residue field — rather than a raw
coordinate `Type`.  No instance of `ReductiveClosureTarget` is constructed and
nothing in the project consumes it.

The payoff is recorded conditionally:

```lean
def ContractedClosureData.toHopfIdeal      : HopfIdeal D.R D.ambient.Coord
def ContractedClosureData.toClosedSubgroup : D.ambient.ClosedSubgroup
def ContractedClosureData.closureGroup     : AffineGroupHopf.{u,v} D.R
```

so that the exact gain from closing the first layer is visible: the contraction
becomes an honest Hopf ideal, hence an honest closed subgroup, hence an honest
affine group in the sense of
`RequestProject/Concrete/AffineClosedSubgroup.lean`.

### The precise obstruction in `closure_comul_stable`

With `A = O(G_R)`, `A_K = O(G_K)`, `I = ι⁻¹(J)`:

* `Δ_K(ι a) = (ι ⊗ ι)(Δ_R a)` lies in `J ⊗ A_K + A_K ⊗ J` for `a ∈ I`;
* one wants `Δ_R a ∈ I ⊗ A + A ⊗ I`.

Descending requires three separate inputs:

1. injectivity of `A ⊗_R A → A_K ⊗_K A_K` (available when `A` is `R`-free, e.g.
   for `GL`);
2. exactness of localization, giving `S⁻¹N = N_K` for `N = I⊗A + A⊗I`;
3. **denominator saturation**: `N = N_K ∩ (A ⊗_R A)`, equivalently that
   `(A/I) ⊗_R (A/I)` is `S`-torsion-free.

Input 3 is the real gap.  It follows from flatness of `A/I` — which is exactly
what one is trying to prove — and it does **not** follow from torsion-freeness
of `A/I`.

## 5. Comparison with Vasiu's own route

Vasiu does **not** obtain flatness from torsion-freeness.  In §4.3.7 3) he
reduces flatness to fibre reductivity: "*Simple arguments at the level of
tangent spaces and of reduction to the case `R` noetherian, show that a) follows
from b)*".  So the source order of business is

```text
fibre reductivity  ⇒  flatness  ⇒  group subscheme  ⇒  reductive group scheme
```

and not

```text
torsion-free  ⇒  flat.
```

Any future attempt in this project must follow the source order.

**What of the current verified AE.3 material could eventually feed the
fibre-reductivity step.**  The AE.3 local-algebra layer already contains
verified special-fibre and tangent-level material — the special-fibre and
normalized-root cores, the nilpotent-torus alignment over overlaps, and the
reduced-overlap machinery.  Those are statements about the *fibres* of the AE.3
situation, which is the side of Vasiu's implication b) ⇒ a).  They are therefore
the plausible eventual input to `closure_fibre_reductive`; they are **not**
inputs to `closure_flat` directly, and no such link is claimed or formalized
here.

## 6. No public migration

`SchematicClosure : Set AmbientGL`, the field of
`VasiuICM.FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData` in
`RequestProject/Conditional/AffineAmalgamatedGroup.lean` that the public
Claim 5.9.2 chain consumes, is **unchanged**, as are `closureMinimality`,
`flatGenericDensity` and `amalgamatedGroup_eq_schematicClosure`.  The migration is deliberately deferred until this target has
been obtained and audited.

Prerequisites before any migration can be contemplated:

1. a definition of a reductive group scheme (to instantiate `IsReductiveAffineGroup`);
2. ~~base change of Hopf algebras, so that `O(G_K)` is *constructed* rather than
   supplied as a datum with two compatibility fields~~ — **done**, see
   `RequestProject/Concrete/AffineGroupBaseChange.lean`;
3. the denominator-saturation theorem of §4, or a flatness proof that bypasses
   it;
4. a source-faithful instance of `GenericFibreSubgroupData` over the bases of
   §1, with `G` a reductive subgroup of `GL`.

## 7. Verification

```bash
lake build RequestProject.Open.FlatSchematicClosureTarget   # success
bash scripts/run_semantic_gates.sh                          # gates: PASS
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log      # no matches
lake build                                                  # success
```

`AUDIT/gate_report.md`: `0 violations, 113 findings`.  No `sorry`, no `axiom`,
no new suppression in the new file.
