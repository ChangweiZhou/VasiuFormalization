# Correction: the schematic-closure feasibility analysis, and two AE.3 pilot typing repairs

This report corrects a mathematical error in the previous round's feasibility
analysis of the schematic closure of a generic-fibre subgroup, and records two
typing repairs made to the represented AE.3 pilot.

It changes no endpoint and no proof: the error was in an audit document, in the
*proposed route* to a future theorem, not in any Lean statement.  Nothing in the
repository ever asserted the false implication in Lean.

---

## 1. The false statement

`HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md` §4 previously described the
schematic closure of a generic-fibre subgroup over an integral base and said,
in the table of candidate notions and again in the target statement:

```text
(b) O(GL_R)/I is R-torsion-free, hence R-flat.
```

i.e. it used the inference

```text
R integral + quotient torsion-free  ⇒  quotient flat.        (FALSE)
```

This is the "cheap route" from a generic-fibre Hopf ideal to a flat schematic
closure.  It is invalid.

## 2. The counter-principle: torsion-free ≠ flat over a general domain

Over a domain `R`:

* flat ⇒ torsion-free — always true;
* torsion-free ⇒ flat — true over a **Prüfer domain** (in particular over a PID
  or a DVR), **false in general**.

Standard witness: `R = k[x, y]` and `M = m = (x, y) ⊆ R`.  `M` is torsion-free
because it is a submodule of the domain `R`; `M` is not flat, since
`Tor_1^R(R/m, m) ≠ 0` (equivalently: `m` is a non-principal ideal of a
2-dimensional regular local/graded ring, and over a noetherian local ring finite
flat = free, while `m` needs two generators and has rank 1).

Why this matters here rather than being a pedantic remark: Vasiu's bases are
*not* DVRs.  §4.3.6 3) and §4.3.7 3)–5') work with

```text
O a DVR;
R a noetherian reduced faithfully flat local O-algebra;
R_0 a noetherian integral local O-subalgebra with R = R_0^sh;
quotients R/I_i by intersections of codimension-zero primes;
completions of such rings.
```

These may have dimension > 1, so the Prüfer hypothesis is unavailable and the
implication cannot be used.

## 3. Vasiu's exact warning, §4.3.7 (3)

Verbatim from `arXiv-math0307098v1`, §4.3.7, Remark 3):

> Let $R_0$ be an integral ring and let $M_{R_0}$ be a free $R_0$-module of
> finite rank.  Let $\mathcal K_0$ be the field of fractions of $R_0$ and let
> $G_{\mathcal K_0}$ be a subgroup of $GL(M\otimes\mathcal K_0)$.  It is not
> always true (cf. [BT, 3.2.15]) that the Zariski closure $G_{R_0}$ of
> $G_{\mathcal K_0}$ in $GL(M_{R_0})$ is a group subscheme of $GL(M_{R_0})$.
> However, $G_{R_0}$ is a group subscheme of $GL(M_{R_0})$ if it is a flat
> scheme over $R_0$.

and, in the same remark, on reductivity:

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

Compressed to the three claims that the corrected documents must respect:

```text
The Zariski closure need not be a group subscheme.
If it is flat, it is a group subscheme.
To prove it reductive one must establish flatness and reductivity of fibres.
```

Note the direction of the last sentence in the source: flatness is obtained
**from fibre reductivity**, by a tangent-space argument.  The source never
derives flatness from torsion-freeness, and the project must not paraphrase it
as saying the closure is automatically flat.

## 4. The corrected Hopf-contraction obstruction

Setting.  `R` an integral domain, `S = R \ {0}`, `K = Frac R`, `A` a commutative
Hopf `R`-algebra, `A_K := A ⊗_R K = S⁻¹A`, `ι : A → A_K` the localization map,
`J ⊆ A_K` a Hopf ideal, and `I := ι⁻¹(J)`.

### 4.1 What is automatic

| statement | needs |
| --- | --- |
| `I` is an ordinary ideal of `A` | nothing (preimage of an ideal) |
| `A/I → A_K/J` is injective | nothing (`I` is a contraction) |
| `A/I` is `R`-torsion-free, when `A` is | injectivity of `ι`; **and the argument stops here** |
| `ε(I) = 0` | injectivity of `R → K` only — **no tensor exactness** |
| `S(I) ⊆ I` | naturality of the antipode under localization — **no hypothesis at all** |

Proofs of the last two, which are the ones the prompt asks to separate out:

* **Counit.** `ε_K ∘ ι = (R → K) ∘ ε_R`.  For `a ∈ I`, `ι a ∈ J` and `ε_K(J)=0`,
  so `(R → K)(ε_R a) = 0`; `R → K` is injective over a domain, so `ε_R a = 0`.
* **Antipode.** `S_K ∘ ι = ι ∘ S_R`.  For `a ∈ I`, `ι(S_R a) = S_K(ι a) ∈ J`
  since `S_K(J) ⊆ J`; hence `S_R a ∈ ι⁻¹(J) = I`.

Neither uses exactness of `⊗`, because neither statement mentions a tensor
product.

### 4.2 What is not automatic

```text
Δ_R(I) ⊆ I ⊗_R A + A ⊗_R I.
```

Let `N ⊆ A ⊗_R A` be the sum of the ranges of `I ⊗_R A → A ⊗_R A` and
`A ⊗_R I → A ⊗_R A`, and `N_K ⊆ A_K ⊗_K A_K` the analogue built from `J`.  The
generic hypothesis `Δ_K(J) ⊆ J ⊗ A_K + A_K ⊗ J` gives, for `a ∈ I`, only

```text
(ι ⊗ ι)(Δ_R a) ∈ N_K,
```

i.e. membership **after tensoring with `K`**.  Descending it requires:

1. **comparison map injective**: `A ⊗_R A → A_K ⊗_K A_K` is the localization map
   `A ⊗_R A → S⁻¹(A ⊗_R A)`, injective iff `A ⊗_R A` is `R`-torsion-free.  For
   the ambient `GL_M` this is available: `O(GL_M)` is `R`-free.
2. **localization of the target**: `S⁻¹N = N_K`.  Available: localization is
   exact and commutes with sums of ranges.
3. **denominator saturation**, the actual gap:

```text
N = N_K ∩ (A ⊗_R A)
  ⟺ (∀ s ∈ S, ∀ x ∈ A ⊗_R A, s·x ∈ N ⇒ x ∈ N)
  ⟺ (A ⊗_R A)/N ≅ (A/I) ⊗_R (A/I) is S-torsion-free.
```

Steps (1) and (2) only give `s · Δ_R a ∈ N` for **some** `s ∈ S`.  Removing the
denominator is exactly (3).

### 4.3 The exact theorem that would be needed

> **Comparison / denominator-saturation theorem.**  With the notation above,
> suppose `A ⊗_R A` is `R`-torsion-free and `(A/I) ⊗_R (A/I)` is
> `S`-torsion-free.  Then `Δ_R(I) ⊆ I ⊗_R A + A ⊗_R I`, and therefore `I` —
> already known to satisfy `ε(I) = 0` and `S(I) ⊆ I` — is a Hopf ideal of `A`.

And the honest remark about its hypothesis: `A/I` torsion-free does **not**
imply `(A/I) ⊗_R (A/I)` torsion-free over a general domain.  It does follow if
`A/I` is `R`-**flat**, because a tensor product of flat modules is flat and a
flat module over a domain is torsion-free.  So the cheap route is circular: the
Hopf-ideal condition needs (a form of) flatness, and flatness is precisely what
§4.3.7 3) isolates as the separate requirement, proved in the source from fibre
reductivity.

**Naming rule adopted.**  The contraction `I` is *not* to be given the type
`HopfIdeal` until all three conditions — `comul_mem`, `counit_zero`,
`antipode_mem` — are proved.  Two of the three contract formally; the third does
not.

## 5. The 5A / 5B split

The error invalidates only the proposed cheap route.  It invalidates neither the
affine-group Hopf foundation nor the plan to implement Hopf ideals and ordinary
closed subgroups.  Cluster 5 is therefore split.

**Cluster 5A — selected and implementable.**

```text
Hopf ideals and ordinary closed subgroups of an already-defined affine group.
```

i.e. the generic `HopfIdeal` library, the quotient Hopf algebra, the generic
`ClosedSubgroup` library, and kernels/intersections.  No generic fibre, no
contraction, no flatness anywhere in it.

**Cluster 5B — a later source theorem, explicitly *not* mechanical.**

```text
schematic/flat closure of a generic-fibre subgroup over Vasiu's base.
```

Requires, as four separate pieces of mathematics:

* Hopf-ideal contraction/descent (§4.2–4.3 above);
* flatness of the closure;
* compatibility with the generic fibre;
* Vasiu's fibre-reductivity argument and the minimality of the closure.

## 6. AE.3 pilot typing repairs

Two defects in `RequestProject/Conditional/AE3AffineGroupHopfPilot.lean` were
repaired in the same round.

### 6.1 The overlap symmetry is an isomorphism of affine groups

Previously:

```lean
overlapSymm : ∀ i j, (overlapGroup i j).Coord ≃ₐ[R] (overlapGroup j i).Coord
```

Both sides are the coordinate Hopf algebras of affine groups, so a bare
`AlgEquiv` expresses only an isomorphism of the underlying affine *schemes* and
forgets the group law.  The pinned Mathlib has `BialgEquiv`, so the field is now

```lean
overlapSymm : ∀ i j, (overlapGroup i j).Coord ≃ₐc[R] (overlapGroup j i).Coord
```

and the algebra-level equivalence required by the public, algebra-typed
`FiniteAffineAmalgamDiagram` is **derived**:

```lean
def overlapAlgEquiv (i j) : (overlapGroup i j).Coord ≃ₐ[R] (overlapGroup j i).Coord :=
  (overlapSymm i j).toAlgEquiv
```

so the forgetting is one-directional and cannot be used to supply a weaker
datum.  The recovered content is proved and exposed:

* `overlapSymm_comul` — the symmetry preserves the comultiplication;
* `overlapSymm_counit` — it preserves the counit;
* `overlapSymm_antipode` — it commutes with the antipodes (automatic, via
  `VasiuICM.bialgHom_comp_antipode`).

**Regression guard.**  `RequestProject/Audit/GateTests.lean` now fails the build
if `AE3RepresentedAmalgamPilot.overlapSymm` stops mentioning `BialgEquiv`, or if
`overlapAlgEquiv` / the three content lemmas disappear.  A represented
overlap-group isomorphism therefore cannot fall back to a bare algebra
equivalence without the guard firing.

### 6.2 The cover is nonempty, once, structurally

The descended counit was defined by choosing an index `i₀ : Index`, while
`Index` carried only `Fintype`.

Decision: **the source cover is necessarily nonempty.**  It is a cover of an
actual nonempty affine group scheme in §4.3.6–4.3.7, and formally, with an empty
index set the equalizer is the zero ring, which admits no counit `E →ₐ[R] R`
unless `R` is itself the zero ring; the empty cover is not a degenerate case of
the same theory but a different (and vacuous) one.

So the requirement is recorded once, as a field:

```lean
[indexNonempty : Nonempty Index]
```

and the counit comes in two forms: `descendedCounitAt i₀` (at a chart, with
`descendedCounitAt_eq` showing the chart is irrelevant) and the chart-free
`descendedCounit`, with `descendedCounit_eq : descendedCounit = descendedCounitAt i₀`.
No construction now carries an implicit nonemptiness requirement of its own.  A
guard fails the build if the field is removed.

## 7. Verification

* `lake build RequestProject.Conditional.AE3AffineGroupHopfPilot` — succeeds.
* `lake build RequestProject.Audit.GateTests` — succeeds, and both cluster-5
  guards report.
* `./scripts/run_semantic_gates.sh` — exits 0; no `PANIC` / `loose bvar` /
  `lean_panic_fn` in `AUDIT/build.log`.
* `lake build` — succeeds.
* Target H unchanged: 0 unsuppressed errors, 0 unsuppressed warnings.  No
  suppression was added.
