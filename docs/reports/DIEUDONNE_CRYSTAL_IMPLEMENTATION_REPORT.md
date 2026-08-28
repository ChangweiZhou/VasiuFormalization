> **SUPERSEDED IN PART (round M-CRYS 4A, source-fidelity audit).**
> `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md` is authoritative for the semantics of
> this layer.  Its verdict is **C**: the construction
> `D_n(G) = Hom(G_n, W_n)` described below is **not** the classical
> contravariant Dieudonné module used by Messing/Vasiu (it computes at best the
> unipotent part, and Vasiu's object is the dual Lie algebra of the universal
> vector extension over `R_e`).  The mathematics reported here is retained but
> renamed as a *candidate*: `DieudonneCoefficients` → `HomWittCoefficients`,
> `dieudonneModule` → `homWittCandidateModule`,
> `perfectFieldDieudonneModule` → `perfectFieldHomWittCandidateModule`,
> `DieudonneCrystalExtensionStatement` →
> `HomWittCandidateCrystalExtensionStatement`,
> `FVModule.hodgeFiltered` → `FVModule.verImageFiltered`, and the files
> `DieudonneCoefficients.lean`, `DieudonneOfPDivisibleGroup.lean`,
> `DieudonnePerfectField.lean` are now `HomWittCoefficients.lean`,
> `HomWittCandidateModule.lean`, `HomWittCandidatePerfectField.lean`.
> Read every occurrence of "the Dieudonné module" below as "the `Hom`-into-Witt
> candidate module".

# M-CRYS 4 — Dieudonné crystal + de Rham realization: implementation report

Target M, crystalline program, round 4.  Run after M-CRYS 3
(`WITT_PD_CRYSTALLINE_FOUNDATION_REPORT.md`).

Everything reported here builds under Lean v4.28.0 / Mathlib v4.28.0 with
focused builds of each new module.  No new module contains `sorry`, `admit`,
`axiom`, `unsafe`, `@[implemented_by]` or `native_decide`; `#print axioms` on
every principal declaration returns only `propext`, `Classical.choice`,
`Quot.sound` (see `RequestProject/Scratch/DieudonneCrystalAxiomAudit.lean`).

New modules:

| module | content |
|---|---|
| `RequestProject/Crystalline/FVModule.lean` | the target category: `Λ`-module + `σ`-linear `F` + `σ⁻¹`-linear `V` + `FV = VF = p`; morphisms; the **dual** object; the finite-freeness predicate |
| `RequestProject/Crystalline/GroupObjectModule.lean` | `Λ`-module structures on `Hom`-groups of commutative group objects; pre-/post-composition as (semi)linear maps |
| `RequestProject/Crystalline/DieudonneCoefficients.lean` | the Witt coefficient object `W_n` with `F`, `V`, truncation, `Λ`-module-scheme structure (structured input; see §2) |
| `RequestProject/Crystalline/DieudonneOfPDivisibleGroup.lean` | **the construction** `D(G) = lim_n Hom(G_n, W_n)` from an actual `PDivisibleGroup`, with `F`, `V`, `FV = VF = p` proved; contravariant functoriality |
| `RequestProject/Crystalline/HodgeFiltration.lean` | the actual Hodge filtration `V·M ⊆ M` as a `Submodule`, `p·M ⊆ V·M`, the quotient killed by `p`; `FilteredFVModule` |
| `RequestProject/Crystalline/DieudonnePerfectField.lean` | instantiation at `S = Spec k`, `Λ = W(k)`, `σ` = Witt Frobenius; the Hodge quotient as an actual `k`-vector space; the two classical boundaries |
| `RequestProject/Crystalline/DieudonneCrystalBoundaries.lean` | the crystal-extension, universal-vector-extension and de Rham-comparison statements, all typed and indexed by the actual objects; uniqueness of the universal vector extension **proved** |
| `RequestProject/Crystalline/FModuleTensor.lean` | `F`-modules, tensor products and tensor powers (round §9) |
| `RequestProject/Audit/DieudonneCrystalGuards.lean` | build-failing guards |

---

## 1. Source convention audit (frozen)

Read from Va3 §5.2 (`Va3_src/Va3_2003.tex`) and frozen for the whole crystalline
program:

| item | convention fixed |
|---|---|
| variance | **contravariant**.  Va3 §5.2.2 obtains the crystal as "the dual of the Lie algebra of the universal vector extension"; the realization of an abelian scheme is `H¹`, a contravariant functor. |
| duals | duals are taken on the *module* side.  `D(G)^∨` is `Hom_{W(k)}(D(G), W(k))` with `F` and `V` exchanged (`FVModule.dual`). |
| Frobenius | `F = Φ_M` is `σ`-**semilinear**: `F(a m) = σ(a) F(m)`, `σ` the Witt Frobenius of `W(k)`.  On the coefficient side it is the Frobenius of `W_n`, and `D(G)` receives it by **post-composition**. |
| Verschiebung | `V` is `σ⁻¹`-semilinear: `V(σ(a) m) = a V(m)`; again by post-composition with the Verschiebung of `W_n`. |
| the relation | `F V = V F = p` (both orders), on the nose, not up to isogeny. |
| filtration | the Hodge filtration is `F¹(M) ⊆ M` with `p·M ⊆ F¹(M)`; concretely `F¹(M) = V·M`.  Its quotient is a `k`-vector space (proved). |
| `H¹_dR` | Va3 identifies the evaluation at `W(k)` with `H¹_dR(A/W(k))`.  Because our `D` is `Hom(−, W)`, the comparison is stated in the requested dual form `D(A[p^∞]) ≅ H¹_dR(A/W(k))^*`, with `F¹` corresponding to the annihilator of `ω_A`. |

Nothing was coded before this table was fixed; every declaration below follows
it.

## 2. Finite locally free `p`-group schemes: which construction is tractable?

Audited routes for the minimum Dieudonné evaluation of an actual finite locally
free commutative group scheme `G` killed by `p^n`:

| route | verdict in the pinned library |
|---|---|
| crystalline `Ext` | not available: no crystalline site, no `Ext` of abelian sheaves on it, no sheaf cohomology of schemes at all. |
| universal vector extension | not available: no `𝔾ₐ` as a `Scheme`-valued group object (no Hopf-algebra → scheme-group-object bridge), hence no class of vectorial group schemes.  Isolated as a boundary in §6. |
| Lie algebra / `ω = e^*Ω¹` | not available: Mathlib has `KaehlerDifferential` for algebras but **no sheaf of relative differentials for schemes**, so `e^*Ω¹_{G/S}` cannot be formed. |
| Cartier duality | needs the internal `Hom` into `𝔾ₘ` as a scheme; same missing bridge. |
| **classical Dieudonné over a perfect field, `D(G) = Hom(G, W_n)`** | **feasible, and chosen.**  It needs only (a) the actual `Hom`-group of the actual group objects — Mathlib's `CategoryTheory.MonObj.Hom.commGroup` on the cartesian monoidal category `Over S` — and (b) the coefficient object `W_n`. |

The chosen route is therefore the classical one, and it is honest about its
scope: **no general Dieudonné functor is claimed**.  What is constructed is the
perfect-field object.

### The one structured input

`Va3.Dieudonne.DieudonneCoefficients S Λ σ p` carries the actual `W_n` as
`VasiuICM.CommGroupSchemeOver S`, their actual `Λ`-module-scheme structure
(`ModuleObj`), the actual `F`, `V` and truncation morphisms, and the actual
relations (`frob_semilinear`, `ver_semilinear`, `frob_ver`, `ver_frob`,
`restr_frob`, `restr_ver`, `restr_act`, `act_pPow`).  It is an *input*, exactly
like `VasiuICM.AbelianSchemeCore.IsogenyTheorem` in M-CRYS 2, because
constructing `W_n` as a scheme-valued group object requires the missing
Hopf-algebra bridge.  It is not an axiom: it is a structure, and
`DieudonneCoefficients.trivial` shows the structure is consistent.

Everything else — the module, its `Λ`-action, `F`, `V`, `FV = VF = p`,
semilinearity, functoriality, the filtration — is *constructed and proved*.

## 3. Perfect-field special fibre

`Va3.Dieudonne.perfectFieldDieudonneModule p k Co G`, for `k` a perfect field of
characteristic `p` (`Field k`, `CharP k p`, `PerfectRing k p`), `S = Spec k`,
`Λ = 𝕎 k`, `σ = Va3.WittBase.sigma p k`, produces an actual
`FVModule (𝕎 k) σ p`:

* finite `W(k)`-module: **not proved** — this is boundary
  `DieudonneFiniteFreeStatement` (§10);
* `F`: proved `σ`-semilinear;
* `V`: proved `σ⁻¹`-semilinear;
* `F V = V F = p`: proved (`FVModule.F_V`, `FVModule.V_F` of the constructed
  object; guarded in `Audit/DieudonneCrystalGuards.lean`).

The group-scheme-to-module *equivalence* is isolated separately as
`DieudonneFullyFaithfulStatement` — a typed bijectivity statement about the
actual map `dieudonneMap` — and is not used anywhere.

## 4. Passage to the `p`-divisible group

`D(G) = lim_n D_n(G)` with `D_n(G) = Hom_{Over S}(G_n, W_n)`.  In the frozen
contravariant convention the system is an **inverse** system: the transition
`D_{n+1} → D_n` is `f ↦ R ∘ f ∘ ι` where `ι : G_n ↪ G_{n+1}` is the actual
transition morphism of the actual `PDivisibleGroup` and `R : W_{n+1} ↠ W_n` is
the actual truncation.  The limit is realized as an actual `Submodule` of the
product (`compatibleFamilies`), so `D(G)` is an actual `W(k)`-module — there is
no free `DieudonneModule : Type` anywhere in the project.

`F` and `V` are shown to preserve the compatibility condition
(`stageTrans_stageFrob`, `stageTrans_stageVer`) using `restr_frob`/`restr_ver`;
that is what makes them well defined on the limit.

Finite freeness / rank: not available (boundary, §10).

## 5. Crystal structure

Not constructed.  The exact statement of what is missing, typed and indexed by
the actual `p`-divisible group, is

```text
Va3.Dieudonne.DieudonneCrystalExtensionStatement p k Co G
```

= there is an actual `Va3.Crystalline.CrystalOfModules (WittBase.wittDividedPowers p k)`
(the M-CRYS 3 carrier) such that for every `n ≥ 1` its value at the actual PD
thickening `Va3.Crystalline.wittThickening p k hn` (`W_n(k) ↠ k`) receives a
surjection from `D(G)`, semilinear along `W(k) → W_n(k)`, with kernel exactly
`p^n D(G)`.

This is the single major standard theorem that generalizes the perfect-field
evaluation to the crystal (Berthelot–Breen–Messing / Mazur–Messing crystalline
base change).  It is isolated *after* the perfect-field object, as instructed.

## 6. Universal vector extension

Not faked.  What is in the project:

* `VectorExtension Vec A` — an actual extension datum: actual group schemes
  `E`, `ker`, actual homomorphisms `ker → E → A`, actual triviality of the
  composite;
* `IsUniversalVectorExtension X` — the actual universal property: every
  extension receives a unique homomorphism from `X.E` over `A`;
* `isUniversalVectorExtension_unique_iso` — **proved**: two universal vector
  extensions are canonically isomorphic over `A`;
* `UniversalVectorExtensionExistsStatement Vec A` — the boundary: existence.

The class `Vec` of *vectorial* group schemes is an explicit parameter and not a
definition, because `𝔾ₐ` is not constructible as an `AlgebraicGeometry.Scheme`
group object in the pinned library.  That is the precise §6 boundary:

> **Boundary 6.** Construct the additive group scheme `𝔾ₐ` over a base scheme
> (equivalently, a functor from commutative Hopf algebras to
> `VasiuICM.CommGroupSchemeOver (Spec R)`), define `Vec` as the class of group
> schemes isomorphic to a finite product of `𝔾ₐ`, and prove
> `UniversalVectorExtensionExistsStatement Vec A` for an abelian scheme `A`.

## 7. De Rham comparison

Audit result: **algebraic de Rham cohomology is absent** from the pinned
Mathlib.  There is no sheaf of relative differentials for schemes
(`KaehlerDifferential` exists only for algebras; `Mathlib/AlgebraicGeometry/`
contains no `Ω` for morphisms of schemes), and no sheaf/hyper-cohomology of
schemes.  So `H¹_dR(A/W(k))` cannot be constructed here, and, as instructed, it
is isolated *before* the comparison:

* `DeRhamRealization Λ` — the structured datum: an actual `Λ`-module `H1` with
  an actual submodule `omega` (`ω_A ⊆ H¹_dR`);
* `IsCrystallineComparison M dR` — the **typed** comparison: an actual
  `Λ`-linear isomorphism `M ≅ Module.Dual Λ dR.H1` carrying `F¹(M)` onto
  `dR.omega.dualAnnihilator`.  This is not an opaque predicate: it names the
  isomorphism and the filtration condition;
* `CrystallineDeRhamComparisonStatement p k Co A hA dR` — the boundary,
  indexed by an **actual** abelian scheme `A` over `Spec k` through its
  **actual** `p`-divisible group `A.pDivisibleGroup_of_isogeny p hA`.

> **Boundary 7.** Construct `Ω¹_{X/S}` for schemes, then hypercohomology of the
> de Rham complex, then `H¹_dR(A/W(k))` for an abelian scheme, and prove
> `CrystallineDeRhamComparisonStatement`.

## 8. Hodge filtration

Constructed and proved, on the actual object:

* `FVModule.verImage M = V·M` is an actual `Submodule Λ M.carrier`
  (submodule-ness uses the `σ⁻¹`-semilinearity of `V`: `a·V m = V(σ(a)·m)`);
* `FVModule.frobImage M = F·M`, likewise;
* `p·M ⊆ V·M` and `p·M ⊆ F·M` (`p_smul_mem_verImage`, `p_smul_mem_frobImage`),
  directly from `V F = F V = p`;
* **quotient identified**: `M / V·M` is killed by `p`
  (`verQuotient_p_smul_eq_zero`), hence is a module over `W(k)/pW(k) ≅ k`;
  the `k`-module structure is produced as
  `hodgeQuotientModuleOverResidueField` using
  `Va3.WittBase.ker_residue`.  So the Hodge quotient is an actual `k`-vector
  space;
* `FilteredFVModule` packages `(M, F, V, F¹)` with `p·M ⊆ F¹`; the canonical
  Hodge-filtered object is `FVModule.hodgeFiltered`, and
  `perfectFieldHodgeFiltered` is its perfect-field instance.

Identification of the quotient with `Lie` of the dual `p`-divisible group is
part of Boundary 7 (it is a de Rham/crystal statement, not a module statement).

## 9. Tensor compatibility

Not solved in general, as instructed.  What is available:

* **functoriality**: `PDivisibleGroup.Hom` (compatible families of actual group
  scheme homomorphisms) and `dieudonneMap`, an actual morphism of `F`-`V`
  modules `D(H) → D(G)`, contravariant;
* **duals**: `FVModule.dual`, the actual dual module with `F` and `V`
  exchanged, `F_{M^∨} = σ ∘ (−) ∘ V_M`, `V_{M^∨} = σ⁻¹ ∘ (−) ∘ F_M`, with all
  four axioms proved;
* **tensor products**: at the correct level.  A tensor product of two `F`-`V`
  modules satisfies `F V = p²`, so the ambient notion is the `F`-module
  (`FModule`): `FVModule.toFModule`, `FModule.tensor` (diagonal Frobenius,
  semilinearity proved) and `FModule.tensorPow`.

This is exactly the "functorial enough that tensor powers and duals are
meaningful" standard, and it is what a later Hodge-tensor/stabilizer layer will
consume.

## 10. Completion standard reached

**Acceptable partial, with the perfect-field object actual.**

Achieved:
* actual `PDivisibleGroup` → actual `W(k)`-module `D(G)` with actual `F`, `V`,
  `FV = VF = p`, semilinearity — all proved, none caller-chosen;
* actual Hodge filtration as a `Submodule`, with the quotient identified as a
  `k`-vector space;
* actual duals, tensor powers, contravariant functoriality;
* uniqueness of the universal vector extension proved.

Sharply named theorem boundaries, none of them assumed anywhere:

1. `DieudonneCoefficients` — the Witt group scheme `W_n` as an actual scheme
   group object (structured input, §2);
2. `DieudonneFiniteFreeStatement` — `D(G)` is finite free over `W(k)`;
3. `DieudonneFullyFaithfulStatement` — `D` is fully faithful;
4. `DieudonneCrystalExtensionStatement` — the crystal extension (§5);
5. `UniversalVectorExtensionExistsStatement` — existence of the UVE (§6);
6. `CrystallineDeRhamComparisonStatement` — the de Rham comparison (§7).

Not claimed: any general Dieudonné functor beyond the perfect-field
construction; finite freeness or rank; the group-scheme/module equivalence;
Grothendieck–Messing.

---

## The exact next dependency for Grothendieck–Messing

Grothendieck–Messing needs, for a PD thickening `T ↠ T₀` in the M-CRYS 3 test
category and a `p`-divisible group `G₀` over `T₀`, a **bijection between lifts
of `G₀` to `T` and lifts of the Hodge filtration `F¹ ⊆ D(G₀)(T₀)` to a direct
summand of `D(G₀)(T)`**.  Every ingredient of that sentence except the last two
now exists; the single blocking dependency is:

> **Next dependency: `DieudonneCrystalExtensionStatement` (§5) — the evaluation
> of the Dieudonné crystal on a PD thickening, together with its base-change
> (transition) isomorphisms.**

Concretely, the next round must upgrade
`Va3.Dieudonne.dieudonneModule` from a single `W(k)`-module to a
`Va3.Crystalline.CrystalOfModules (WittBase.wittDividedPowers p k)`, i.e.
produce for each object `X` of `Va3.Crystalline.PDThickening` an actual
`X.T`-module `D(G)(X)` and, for each morphism of thickenings, the actual base
change isomorphism (the `isBaseChange` field of `CrystalOfModules`, already
defined in M-CRYS 3).  Only *after* that can the Grothendieck–Messing statement
even be phrased, because its right-hand side is
`{ direct summands of D(G₀)(T) lifting F¹ }`.

Secondary, and needed only for the *abelian-scheme* form of Grothendieck–Messing
(Va3 §5.4.1): Boundary 7, the de Rham realization, which is what identifies
`D(A[p^∞])(W(k))` with `H¹_dR(A/W(k))^*` and `F¹` with `ω_A`.
