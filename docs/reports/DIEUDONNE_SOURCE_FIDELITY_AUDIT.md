# Dieudonné source-fidelity / semantic validation audit

Round: **M-CRYS 4A** (crystalline source-fidelity round).
Scope: the Dieudonné/crystalline layer only. No deformation theory, no
Grothendieck–Messing, no de Rham cohomology was added.

---

# VERDICT: C

**C — WRONG COEFFICIENT / WRONG CONSTRUCTION.**

The object previously presented as "the contravariant Dieudonné module of an
actual `p`-divisible group",

```text
D_n(G) = Hom_{S-groups}(G_n, W_n),      D(G) = lim_n D_n(G),
```

is **not** the classical contravariant Dieudonné module that Messing and Vasiu
use, for two independent reasons, either of which suffices for verdict C:

1. **Wrong coefficient object at the level of classical theory.**  The
   `Hom`-into-Witt formula is the classical description of the contravariant
   Dieudonné module only for **unipotent** finite commutative `p`-group schemes
   killed by `p^n` over a perfect field (equivalently `Hom(G, CW)` with Fontaine
   covectors, again for unipotent `G`).  It fails on multiplicative type:
   `W_n` is unipotent, so `Hom_{k-gr}(μ_{p^n}, W_n) = 0`, whereas the
   contravariant Dieudonné module of `μ_{p^n}` is free of rank one over
   `W_n(k)`.  Truncations of a general `p`-divisible group (e.g. the
   multiplicative part of an ordinary abelian variety, exactly the case Vasiu
   works with in §5.2–5.3) have nonzero multiplicative part, so the formula is
   not a recognized model of the functor there.

2. **Wrong construction relative to the source.**  Vasiu §5.2.2 does not use a
   `Hom`-into-Witt module at all.  His `(M, Φ_M, ∇)` is the evaluation, at the
   thickening attached to `Spec(V/pV) ↪ Spec(R_e)`, of the Frobenius crystal
   *defined by taking the dual of the Lie algebra of the universal vector
   extension* of the abelian scheme `A` (or of its `p`-divisible group), i.e.
   Messing's crystal composed with `Lie` and dualization.  The base ring is the
   divided-power ring `R_e` of §5.2.1, there is a connection `∇`, there is
   **no Verschiebung**, and the filtration `F¹(M)` is defined as the inverse
   image of the Hodge filtration of `H¹_dR(A/V)`.  None of this is present in
   the `Hom`-into-Witt construction, and no comparison theorem was proved.

The mathematics that was already verified is **retained and quarantined**, not
deleted: it is a genuine `F`-`V` module functorially attached to an actual
`p`-divisible group and actual coefficient data, and it is now named as such.

---

## 1. Frozen source convention (Va3 §5.2.2, §5.2.2.1, §5.2.4, §5.4.1)

Read from `Va3_src/Va3_2003.tex` (not inferred from the Lean implementation).

| Aspect | What Vasiu consumes |
| --- | --- |
| Underlying module | `M`, a **free `R_e`-module** of rank `dim_ℚ(W)`; `R_e` is the `p`-adic completion of the divided-power envelope `S_e ⊂ K_0[[T]]` of `R = V_0[[T]]` along `f_e` (§5.2.1) |
| Variance | **Contravariant**: `M` is the *dual* of the Lie algebra of the universal vector extension; `M/F¹(R_e)M = H¹_dR(A/V)` |
| Frobenius | `Φ_M`, a `Φ`-linear endomorphism (`Φ` the Frobenius lift of `R_e` with `Φ(T) = T^p`), `∇`-parallel; `Φ_M(F¹(M)) ⊆ pM`, and `Φ_M : (M + (1/p)F¹(M)) ⊗_{R_e,Φ} R_e ≅ M` (strong divisibility) |
| Verschiebung | **Absent.**  Vasiu never uses a `V` on `M`.  A `V` with `FV = VF = p` exists only on the specialization `(M_0, φ_0) = (M, Φ_M) ⊗_{R_e} V_0`, the classical Dieudonné module of `A_𝔽` over `V_0 = W(𝔽)` |
| Connection | `∇`, integrable, nilpotent mod `p`; `Φ_M` is `∇`-parallel (§5.2.2, §5.4.1) |
| Filtration | `F¹(M) ⊆ M` = inverse image of the Hodge filtration of `H¹_dR(A/V)` under `M ↠ M/F¹(R_e)M = H¹_dR(A/V)`; consequently `F¹(R_e)M ⊆ F¹(M)` (an inclusion, not an equality) |
| Crystal evaluation | Evaluation of a crystal over `V/pV` at the thickening `Spec(V/pV) ↪ Spec(R_e)` (§5.2.2), and §5.2.4 embeds `R_e ↪ B⁺(V)` compatibly with filtrations and Frobenius lifts, giving the `Gal(K̄/K)`-action on `M ⊗_{R_e} B⁺(V)` |
| Universal vector extension | The crystal is "defined by taking the dual of the Lie algebra of the universal vector extension of the abelian scheme `A` (or of the `p`-divisible group of `A`)", citing **[Me]** (Messing, LNM 264) and **[Fa3]** (Faltings, *Integral crystalline cohomology over very ramified valuation rings*) |
| Relation to `H¹_dR` | `M/F¹(R_e)M = H¹_dR(A/V)`; §5.2.2.1: `(M, Φ_M) ⊗_{R_e} V_0 = ` contravariant Dieudonné module of `A_𝔽`, and `(M[1/p], Φ_M) ≅ (M_0, φ_0) ⊗ R_e[1/p]` as Frobenius isocrystals |
| §5.4.1 | For `R̄ = V_0[[z_1,…,z_e]]` and `Ā/R̄` abelian: `M(Ā) = H¹_dR(Ā/R̄)`, free of rank `2 d(Ā)`; `F¹(M(Ā))` a direct summand, free of rank `d(Ā)`; `Φ_A` `Φ_{R̄}`-linear with `Φ_A(F¹) ⊆ p·`, strong divisibility isomorphism, `∇(Ā)` induced from Gauss–Manin. "A variant of Grothendieck–Messing's theory, cf. [Me]" |

Messing's own object (as cited): for a Barsotti–Tate group `G` (or an abelian
scheme) over a base `S`, the universal extension `0 → V → E(G) → G → 0` of `G`
by a **vector group**, and the crystal `Lie E(G)` — a *covariant* object.
Vasiu's `M` is its `Lie`-then-**dual**, hence contravariant, matching
`H¹_dR(A/S) ≅ Lie E(A^∨)` and `(Lie E(A))^* ≅ H¹_dR(A)`.

## 2. Audit of the formula `D_n(G) = Hom(G_n, W_n)`

Candidate classical formulas, kept apart:

| Formula | Reference | Coefficient object | Variance | Level | Transitions | `F`, `V` |
| --- | --- | --- | --- | --- | --- | --- |
| `Hom_{k-gr}(G, W_n)` | classical Dieudonné theory for **unipotent** finite `p`-group schemes killed by `p^n` over perfect `k` | truncated Witt group scheme `W_n` (unipotent) | contravariant | finite, level `n` | `W_n`-truncation / Verschiebung inclusions | post-composition with `F_W`, `V_W` |
| `Hom_{k-gr}(G, CW_k)` | Fontaine's Witt covectors; valid for **unipotent** finite commutative group schemes without a `p^n` bound | covector group `CW` (pro-unipotent) | contravariant | all levels at once | none needed | post-composition |
| Cartier modules / Cartier duality | covariant Dieudonné theory; the multiplicative part is handled by dualizing | `CW`, or the Cartier ring | covariant | — | — | — |
| `Lie E(G)` (Messing) | [Me], LNM 264 | universal vector extension | covariant | BT group, `E(G) = lim E(G[p^n])` | induced by `G[p^n] ↪ G[p^{n+1}]` | crystal Frobenius |
| `(Lie E(G))^*` evaluated at a PD thickening | Va3 §5.2.2, [Fa3] | as above, then dual | **contravariant** | crystal | crystal base change | `Φ_M`, no `V` |

Conclusion of the audit: the current implementation uses the **first** row, and
the first row is a recognized model only on the unipotent part; the source uses
the **last** row.  The two are not identified anywhere in the project.

Two further convention items found while auditing the implementation:

* the inverse system used, `f ↦ R ∘ f ∘ ι` (truncation after restriction along
  `G_n ↪ G_{n+1}`), is *a* choice; the classical system pairs restriction with
  the Verschiebung inclusion `W_n ↪ W_{n+1}`.  Not compared;
* the coefficient object is caller-supplied and is not the Witt group scheme
  (see §8 below).

## 3. Comparison table (required table)

| Vasiu/Messing object | Current Lean object | Exact comparison theorem | Proved? | Action required |
| --- | --- | --- | --- | --- |
| `(M, Φ_M)`: dual Lie algebra of the universal vector extension, evaluated at `Spec(V/pV) ↪ Spec(R_e)` (§5.2.2) | `Va3.Dieudonne.Messing.MessingDieudonneCrystalData` (carrier; existence open) | `Va3.Dieudonne.Messing.MessingDieudonneCrystalExistsStatement` | **no** | build Messing's `E(G)` and its Lie algebra (needs `𝔾ₐ`/vector groups as scheme-valued group objects) |
| the same object, compared with the `Hom`-into-Witt module | `Va3.Dieudonne.homWittCandidateModule` (candidate; fully constructed) | `Va3.Dieudonne.Messing.HomWittCandidateIsMessingRealization` (and its existential form) | **no** | not expected to hold in general: the candidate vanishes on multiplicative type |
| contravariant Dieudonné module of `A_𝔽` (§5.2.2.1) | `Va3.Dieudonne.perfectFieldHomWittCandidateModule` (candidate over `Spec k`) | none | **no** | requires the classical Dieudonné equivalence over a perfect field (covectors + multiplicative part) |
| universal vector extension `0 → V → E(G) → G → 0` (Messing, Ch. IV) | `Va3.Dieudonne.VectorExtension`, `IsUniversalVectorExtension`, `UniversalVectorExtensionExistsStatement`; tower version `Va3.Dieudonne.Messing.UniversalVectorExtensionTower` | uniqueness proved: `isUniversalVectorExtension_unique_iso` | uniqueness **yes**, existence **no** | define vectorial group schemes intrinsically (`𝔾ₐ` as a `Scheme`-valued group object) |
| `Lie` of the universal vector extension | `Va3.Dieudonne.Messing.LieAlgebraDatum` (datum) | none | **no** | a Lie functor for scheme group objects (needs relative differentials for schemes) |
| `F¹(M)` = inverse image of the Hodge filtration of `H¹_dR(A/V)`; `F¹(R_e)M ⊆ F¹(M)`; `Φ_M(F¹) ⊆ pM` | `Va3.Dieudonne.FVModule.verImage` (= `V(M)`) and `FilteredFVModule` carrier; source-side `MessingDieudonneCrystalData.Fil` with `frob_Fil_divisible` | none | **no** | `F¹ = V(M)` is a perfect-field special-fibre theorem only; scope now recorded in the docstrings |
| `M/F¹(R_e)M = H¹_dR(A/V)` | `DeRhamRealization` + `IsCrystallineComparison` (typed statements) | `HomWittCandidateDeRhamComparisonStatement` | **no** | algebraic de Rham cohomology of schemes is absent from the pinned Mathlib |
| crystal structure on all PD thickenings (§5.2.4) | `Va3.Crystalline.CrystalOfModules`; candidate statement `HomWittCandidateCrystalExtensionStatement` | none | **no** | crystalline base change (Berthelot–Breen–Messing) |
| `Φ_M` `Φ`-linear, `∇`-parallel, `∇` integrable/nilpotent mod `p` | `FModule`/`FVModule` semilinearity (proved for the candidate); no connection anywhere | none | **no** (`∇` absent) | connections on crystals; needed before Grothendieck–Messing |

## 4. Quarantine performed (nothing deleted)

Renamed, with docstrings stating the scope explicitly:

| Before | After |
| --- | --- |
| `DieudonneCoefficients` (file `Crystalline/DieudonneCoefficients.lean`) | `HomWittCoefficients` (file `Crystalline/HomWittCoefficients.lean`) |
| `dieudonneModule` (file `Crystalline/DieudonneOfPDivisibleGroup.lean`) | `homWittCandidateModule` (file `Crystalline/HomWittCandidateModule.lean`) |
| `dieudonneMap` | `homWittCandidateMap` |
| `perfectFieldDieudonneModule` (file `Crystalline/DieudonnePerfectField.lean`) | `perfectFieldHomWittCandidateModule` (file `Crystalline/HomWittCandidatePerfectField.lean`) |
| `perfectFieldHodgeFiltered` | `perfectFieldHomWittCandidateVerFiltered` |
| `DieudonneCrystalExtensionStatement` | `HomWittCandidateCrystalExtensionStatement` |
| `DieudonneFiniteFreeStatement`, `DieudonneFullyFaithfulStatement` | `HomWittCandidateFiniteFreeStatement`, `HomWittCandidateFullyFaithfulStatement` |
| `CrystallineDeRhamComparisonStatement` | `HomWittCandidateDeRhamComparisonStatement` |
| `FVModule.hodgeFiltered` | `FVModule.verImageFiltered` |

New source-facing carrier: `RequestProject/Crystalline/MessingDieudonneCrystal.lean`,
namespace `Va3.Dieudonne.Messing`, whose load-bearing content follows Vasiu's
definition in order — universal vector extension (`UniversalVectorExtensionTower`,
with Messing's universality at each finite level and transitions covering
`G_n ↪ G_{n+1}`) → `Lie` (`LieAlgebraDatum`) → dual (`dualLevel`, surjective,
compatible with the transitions, separating) → crystal (`crystal : FModule`,
free, finite, with `Fil` and `Φ_M(F¹) ⊆ pM`).  Existence is exactly one boundary,
`MessingDieudonneCrystalExistsStatement`; the candidate does not discharge it.

## 5. Universal vector extension audit

Findings and corrections (all applied in this round):

* **Vectorial group.**  Still a caller-supplied predicate `Vec`, because `𝔾ₐ`
  is not available as an `AlgebraicGeometry.Scheme`-valued group object in the
  pinned Mathlib.  Recorded as a boundary; it means `Vec` itself is not
  source-certified.
* **Exact sequence orientation.**  Corrected/annotated: the extension is
  `0 → V → E(G) → G → 0`, with the vectorial group as **kernel** and `G` as
  quotient.  This is what the fields `incl`/`proj` encode; the docstring now
  says so.
* **Exactness was missing.**  The old structure only required
  `incl ≫ proj = 1`, which is satisfied by non-extensions.  Two fields were
  added: `proj_epi` (`proj` is an epimorphism) and `incl_isKernel` (`incl`
  realises `ker` as the categorical kernel of `proj`).
* **Of `G` or of `G^∨`?**  Of `G` itself (Messing).  The dual enters only
  through the vector group (`V = ω_{A^∨}` for an abelian scheme).  Consistency
  check with the source: `Lie E(A^∨) ≅ H¹_dR(A)`, so `(Lie E(A))^* ≅ H¹_dR(A)`,
  which matches Vasiu's `M/F¹(R_e)M = H¹_dR(A/V)`.
* **Lie or its dual?**  Messing's crystal is `Lie E(G)` (covariant); Vasiu takes
  the **dual**.  The new carrier keeps the order `Lie` then dual explicit.
* **Attached to the BT group or its dual?**  To the BT group (Vasiu: "of the
  abelian scheme `A` (or of the `p`-divisible group of `A`)").  The tower
  structure attaches universal extensions to the actual levels `G_n`.
* **Universal property.**  Initiality among vector extensions of `A` — the
  form Messing uses (equivalently, pushout along a unique map of vector
  groups).  Unchanged, and uniqueness remains proved.

## 6. Audit of `F` and `V`

| Claim | Status |
| --- | --- |
| `F` is `σ`-semilinear on the candidate | **algebraically proved on candidate** (`FVModule.F_semilinear` for `homWittCandidateModule`) |
| `V` is `σ⁻¹`-semilinear on the candidate | **algebraically proved on candidate** |
| `F V = V F = p` on the candidate | **algebraically proved on candidate** |
| These are the operators of the source object | **not source-certified.**  Vasiu's object has only `Φ_M`, and over `R_e` no Verschiebung exists; a `V` appears only after specialization to `V_0 = W(𝔽)` |
| The axioms pin the *direction* of `F` | **false.**  `Va3.Dieudonne.SourceFidelityAudit.swapFV` exchanges `F` and `V` (replacing `σ` by `σ⁻¹`) and satisfies every axiom of `HomWittCoefficients`; `swapFV_stageFrob`/`swapFV_stageVer` show the resulting candidate has `F` and `V` interchanged |
| Strong divisibility `Φ_M : (M + (1/p)F¹(M)) ⊗_{R_e,Φ} R_e ≅ M` | **absent** from the project; only the weaker `Φ_M(F¹) ⊆ pM` is carried by the new source-facing datum |

## 7. Hodge filtration audit

Vasiu's `F¹(M)` (§5.2.2) is the inverse image of the Hodge filtration of
`H¹_dR(A/V)`, over `R_e`, and the source asserts only the inclusion
`F¹(R_e)M ⊆ F¹(M)`.  The equality `F¹ = im(V)` is a theorem of classical
Dieudonné theory **over a perfect field**, i.e. for the special fibre
`(M_0, φ_0)` of §5.2.2.1 — and it is not proved in this project either.

Actions taken: `FVModule.hodgeFiltered` was renamed `FVModule.verImageFiltered`;
the docstrings of `verImage`, `FilteredFVModule` and
`perfectFieldHomWittCandidateVerFiltered` now state the scope (perfect-field
special fibre, unproved identification, no validity over `R_e`); the
source-facing datum carries `Fil` with Vasiu's own axiom
(`Φ_M` divisible by `p` on `Fil`) and never defines it as an image of `V`.

## 8. Dieudonné coefficient structure audit

* **(a) Is it the right coefficient object?**  No.  It is a *parameter* whose
  axioms the truncated Witt group schemes satisfy but do not characterise;
  and even the genuine `W_n` would only give the unipotent part (§2).
* **(b) Are all fields mathematically required?**  For the candidate
  construction, yes: `act` gives the module structure, `Frob`/`Ver` give `F`/`V`,
  `restr` gives the inverse system, `restr_frob`/`restr_ver`/`restr_act` make
  the levelwise operators compatible with it, `act_pPow` records that `p^n`
  kills `W_n`.  `act_pPow` is in fact *not used* by any theorem of the layer; it
  is retained as a fidelity constraint on intended instances.
* **(c) Does any field follow from the Witt-vector ring API?**  No: the fields
  are about `Scheme`-valued group objects, whereas Mathlib's `WittVector` API is
  ring-theoretic.  Nothing here can be derived from it without the missing
  Hopf-algebra-to-group-scheme bridge.
* **(d) Does `HomWittCoefficients.trivial` risk vacuity?**  Yes, and the risk is
  now demonstrated rather than hypothesised: see §9.  Classification: the
  coefficient package is an **implementation parameter**, not a source object;
  the file is named and documented accordingly.

## 9. Hostile anti-vacuity test (result: the machine is generic)

Executed in `RequestProject/Audit/DieudonneSourceFidelityGuards.lean`; all
statements below are proved Lean theorems (axioms: `propext`,
`Classical.choice`, `Quot.sound`).

* `homWittCandidate_trivialCoefficients_subsingleton`: with the degenerate,
  manifestly non-Witt coefficient object, **every** actual `p`-divisible group —
  of any height — receives the zero `F`-`V` module, with all the layer's
  theorems (`F` `σ`-semilinear, `V` `σ⁻¹`-semilinear, `FV = VF = p`, filtration,
  quotient killed by `p`) still holding.  Since the classical Dieudonné module
  of a group of height `h` is free of rank `h`, the machinery cannot be the
  source functor on its own.
* `swapFV`, `swapFV_stageFrob`, `swapFV_stageVer`: the coefficient axioms are
  invariant under interchanging Frobenius and Verschiebung, so they do not even
  fix which operator is the Frobenius.
* `messing_lieDual_subsingleton_of_trivial_candidate_realization`: conversely,
  the *source-facing* carrier does constrain its crystal — if the trivial-
  coefficient candidate were a Messing realization of a datum `D`, then every
  `Dual Λ (Lie E(G_n))` in `D` would vanish.  So the trivial instance cannot
  discharge the source-facing boundary.

No theorem was weakened to make any of these pass.

## 10. Guards

* `RequestProject/Audit/DieudonneSourceFidelityGuards.lean` — the hostile tests
  above plus type-level separation checks (the Messing carrier is a different
  type, indexed by the actual `p`-divisible group; the only bridge is the
  unproved comparison; the exactness fields of `VectorExtension` are present;
  Vasiu's filtration axiom is the `p`-divisibility of `Φ_M`).
* `RequestProject/Audit/DieudonneCrystalGuards.lean` — retained, retitled as
  guards for the *candidate* layer.
* `scripts/check_dieudonne_source_fidelity.sh` — textual guards: the
  pre-quarantine identifiers may not reappear; the source-facing file may not
  mention the trivial coefficient object; `MessingDieudonneCrystalData` may not
  be used (or constructed) outside its file and the guards; the comparison may
  not be turned into a theorem; no Lean file may call an object "the Vasiu
  Dieudonné crystal".  Currently: all checks pass.

Focused builds used throughout: `RequestProject.Crystalline.MessingDieudonneCrystal`,
`RequestProject.Audit.DieudonneCrystalGuards`,
`RequestProject.Audit.DieudonneSourceFidelityGuards`,
`RequestProject.Scratch.DieudonneCrystalAxiomAudit` — all build, no `sorry`, no
new axioms.

## 11. Smallest next mathematical construction needed

Grothendieck–Messing deforms `Lie E(G)` (equivalently its dual) along a PD
thickening; it cannot be built on the current object.  The smallest next
construction, in dependency order:

1. **Vector groups as actual group schemes**: the additive group scheme `𝔾ₐ`
   over a base scheme, and the vector group `V(F)` of a locally free sheaf, as
   `AlgebraicGeometry.Scheme`-valued commutative group objects.  This requires
   the missing Hopf-algebra-to-affine-group-scheme bridge and would also make
   the class `Vec` intrinsic instead of a parameter.
2. **Existence of the universal vector extension** of a finite locally free
   commutative group scheme, hence of each level `G_n` (Messing, LNM 264,
   Ch. IV), giving an actual `UniversalVectorExtensionTower`.
3. **A Lie functor** for these group schemes (invariant derivations / the
   conormal sheaf along the unit section), replacing `LieAlgebraDatum` by a
   construction, so that `Lie E(G_n)` and its dual are actual objects.

Only after (1)–(3) does the object Vasiu §5.2.2 names exist in the project; the
crystal structure over PD thickenings and the connection `∇` come after that,
and Grothendieck–Messing after those.

---

SAFE TO BUILD GROTHENDIECK–MESSING ON CURRENT OBJECT: NO
