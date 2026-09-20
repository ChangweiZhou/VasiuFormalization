# K-CERT rescue round — required checkpoint report

New modules (no existing module was modified):

* `RequestProject/External/FLT/LevelModuliPackage.lean` — ported donor
  representability core;
* `RequestProject/Concrete/LevelModuliTower.lean` — the represented
  principal-level tower, its transition morphisms, and its **actual inverse
  limit** with the limit universal property;
* `RequestProject/Conditional/CofinalLevelLimit.lean` — the projective-limit
  clause through a cofinal family of levels;
* `RequestProject/Vasiu/StandardModularActualPrimeToPTower.lean` — the reduced
  K-CERT residual datum, with faithful flatness of the full object as a
  **theorem**, and the principal-level route to `isLimitOfLevels`.

Companion document: `K_CERT_DONOR_AUDIT.md` (Part A).

The whole project builds (`lake build`, 9031 jobs) with no `sorry`, no `admit`,
no added axiom and no unsafe declaration; `#print axioms` on every new endpoint
reports only `propext`, `Classical.choice`, `Quot.sound`.

---

## 1. Which FLT donor files were inspected

The pinned donor `anthropics/fermats-last-theorem@aa2d8b34…` was fetched and
inspected in full (1450 `Definitions/`, 29511 `Theorems/`, `P2M/Sol/`).  The
files required by Part A, their contents and their **measured** minimal
dependency closures are tabulated in `K_CERT_DONOR_AUDIT.md` §A.1:
`Def_ModularCurve_LevelModuliPackageAbs` (2 modules / 169 lines),
`Def_ModularCurve_LevelModuliPackage`,
`Thm_…_exists_levelModuliPackageAbs_restrictScalars_gamma0Pow` (30 / 5 534),
`Thm_…_exists_levelModuliPackageAbs_trivial_of_isUnit_two_three_gamma0Pow`
(189 / 29 394),
`Thm_…_smooth_tensorProduct_levelModuliPackageAbs_gamma0Pow_of_isFractionRing`
(581 / 100 204), `Thm_…_gl2Laws_of_not_dvd` (100 / 37 126), the `levelAutBar`
family, and the Néron-model / good-reduction material
(`…exists_neronModelPropertyBundle_genericFibre_iso…`, 578 / 91 074;
`…exists_injective_specialize_isTorsionPoint_of_isUnramifiedAt`, 22 / 3 668).
There is no `NeronOggShafarevich` namespace in the donor.

## 2. Which were actually ported

`Def_ModularCurve_LevelModuliPackage` + `Def_ModularCurve_LevelModuliPackageAbs`
— the genuine representability structure `LevelModuliPackageAbs` with
`classify`, `map_classify`, `classify_unique`, and the moduli-datum interface —
adapted to Lean 4.28 / Mathlib v4.28.0 as
`RequestProject/External/FLT/LevelModuliPackage.lean` (namespace
`VasiuICM.LevelModuli`; the unused semilinear-twist block was dropped; licence
and provenance in `third_party/fermats-last-theorem`).

Nothing else was ported.  The reason is measured, not stylistic: the smallest
donor closure producing an actual finite modular level is 189 modules /
29 394 lines of Mathlib-4.33 source plus a custom elaborator (`P2M/Util.lean`)
and Mathlib-4.33-specific `attribute [-instance]` preambles; the geometric
statements need 581 modules / 100 204 lines.  This project is pinned to
Mathlib v4.28.0.

## 3. The principal-level finite model construction

Partially achieved, in the represented (affine) setting and **not** for the
actual modular moduli problem.  `LevelModuli.PrincipalLevelTower A` packages: an
index preorder of levels (`i ≤ j` = "level `j` refines level `i`"), a moduli
datum per level, an affine representing package per level
(`LevelModuliPackageAbs`, i.e. donor representability — no ad hoc coordinate
scheme), and the level-forgetting maps with their identity/transitivity laws.
From this, `PrincipalLevelTower.obj i = Spec B₀ i` is the finite model and
`PrincipalLevelTower.structMor i` its morphism over `Spec A`.

What is **not** done: the actual modular data `M_N` for `K(N)^p` with `3 ∣ N`,
`p ∤ N` over `O_(v)`, their smoothness/finite type, and the comparison
`principalLevelModel 3 ≅ modularIntegralLevelThreeModel`.  These are exactly the
donor rows rejected in item 2; no substitute was invented.

## 4. Transition construction and finite-étale proof

Constructed, from the moduli universal property, never from an arbitrary
categorical choice:

* `LevelModuli.levelHom P P' F` — the `A`-algebra map classifying the forgotten
  universal point of the finer level;
* `levelHom_id`, `levelHom_comp` — identity and composition;
* `PrincipalLevelTower.transition`, `transition_refl`, `transition_comp`,
  `transition_structMor` — the same on spectra, over `Spec A`;
* `LevelModuli.packageEquiv` — uniqueness of the representing package, so a
  level does not depend on its presentation.

Finiteness, étaleness and surjectivity of the transitions are **not** proved:
they are properties of the modular moduli problem (donor closure ≥ 581 modules),
not of the formal tower.

## 5. Cofinality theorem for principal levels

Isolated as exactly one statement, as Part D allows, and not assumed anywhere:
`StandardModularActualPrimeToPTower.PrincipalLevelsCofinal p hp` — every compact
open subgroup of `G^ad(𝔸_f^p)` contains a principal level `K(N)^p`.  A search of
the repository and of pinned Mathlib found no neighbourhood-basis result for the
represented prime-to-`p` adelic group from which it follows; proving it means
proving that the principal levels are a fundamental system of neighbourhoods of
the identity for the coordinate-evaluation topology on the points of the adjoint
Hopf algebra over the away-from-`p` adele ring.  That is left open, and every
consequence of it below is stated with it as an explicit hypothesis.

The general half of the argument *is* proved, without hypotheses:

* `FiniteLevel.IsCofinalLevelIndex`, `FiniteLevel.isCofinalLevelIndex_of_below`
  (cofinality below a base level upgrades to cofinality, by intersecting
  levels);
* `FiniteLevel.FiniteLevelSystem.isLimitOfLevels_of_cofinal` — the
  projective-limit clause over a cofinal family implies the clause over **all**
  compact open levels, and `…cofinal_of_isLimitOfLevels` for the converse;
* `StandardModularActualPrimeToPTower.isLimitOfLevels_of_principal` — the same
  at the actual modular levels: given `PrincipalLevelsCofinal`, the limit
  property along the principal congruence tower gives the `isLimitOfLevels`
  clause of `ModularPrimeToPICM`.

`FiniteLevelSystem` was **not** weakened to principal levels.

## 6. Arbitrary compact-open quotient construction

Not done.  Producing `𝓜/H` as the quotient of `M_N` by the finite deck group
`H/K(N)^p` needs the actual modular `M_N` (item 3) and the deck action (item 10);
the project's `FiniteGroupQuotient` / `IsFiniteLevelQuotient.of_factorization`
layer is unchanged and remains the intended consumer.

## 7. Actual inverse-limit model

Done, in the represented setting: `PrincipalLevelTower.limitModel :=
Spec (colim_i B₀ i)`, with

* `proj i : 𝓜 ⟶ M_i` and `proj_transition`;
* `limitCone`, `limitConeIsLimit` — an actual limit cone, obtained because
  `Scheme.Spec` is a right adjoint and therefore carries the colimit cocone of
  coordinate rings to a limit cone of schemes;
* `existsUnique_lift` — the universal property in exactly the shape of the
  `isLimitOfLevels` clause;
* `limitStruct`, `proj_structMor` — the limit is a scheme over `Spec A` and the
  projections are morphisms over it;
* `nonempty_principalLevelTower` — the machinery is inhabited, so these
  universal properties are not vacuous.

This uses the colimit of coordinate rings directly rather than
`ProEtale.hasLimit_diagram_of_affine`; the two agree in content (that theorem is
the same `Spec`-of-colimit statement for `FiniteEtaleTower`), but the direct
construction gives the projections and the universal property in usable form.

## 8. Proof of `isLimitOfLevels`

Not discharged for the actual modular carrier: it is still one of the residual
clauses, because items 3–6 are missing.  What is proved is the reduction of item
5: `isLimitOfLevels` follows from the principal-level limit property plus
`PrincipalLevelsCofinal`, and for a represented principal tower the
principal-level limit property is item 7's `existsUnique_lift`.

## 9. Proof of model flatness/surjectivity

**Done — these are now theorems, not source clauses.**
`ActualModularPrimeToPTowerSource.model_flat` and `.model_surjective` prove
[Va3, 3.2.3 1)] for the actual modular carrier from the remaining clauses:
`𝓜 ⟶ Spec O_(v)` factors as `𝓜 ⟶ 𝓜/K(3)^p ⟶ Spec O_(v)`; the first morphism is
flat and surjective because it is a Vasiu pro-étale cover
(`isProEtaleAtBaseLevel`), and the second is, through the production's
`levelThreeIso`, the structure morphism of `modularIntegralLevelThreeModel`,
which is smooth (hence flat) and surjective.  Supporting lemmas:
`levelThree_structMor_flat`, `levelThree_structMor_surjective`.

The commutative-algebra route of Part G (filtered colimits of faithfully flat
algebras) was therefore not needed for this reduction; pinned Mathlib has no
`Module.Flat` stability under directed colimits, and that lemma remains the
isolated algebraic gap if one wants flatness *directly* from the tower instead
of through the base level.

## 10. Construction of the full Hecke action

Not constructed.  Route 1 needs the donor relabelling closure (100 modules /
37 126 lines, item 2); route 2 needs the full model and its extension property
first.  No arbitrary `HeckeAction` was postulated, and nothing in this round
weakens the action clause.

## 11. Exact status of `levelwiseExtension`

Unchanged and still a source clause, in its original shape.  The donor audit
(§A.2) locates the relevant donor material precisely — Néron-model existence
over a henselian DVR (578 modules / 91 074 lines) and the specialisation
injectivity for prime-to-`p` torsion at an unramified prime (22 modules /
3 668 lines) — and records that neither is stated about level structures on the
modular tower, so even a successful port would leave the bridge
"full prime-to-`p` level structure ⟹ good reduction and unique extension of the
level structures" to be proved.  That bridge is the one precise source-facing
theorem this round would isolate; it is *not* asserted in the repository, so no
conclusion-shaped assumption was added.

## 12. Exact remaining K-CERT field count

Before this round (`K_CERT_ROUND_REPORT.md`): **12 clauses** (14 structure
fields) in `ActualModularPrimeToPSource`.

After this round: **10 clauses** (12 structure fields) in
`ActualModularPrimeToPTowerSource`:

1. `model`; 2. `action`; 3. `levels`; 4. `isSmoothTower`;
5. `isProEtaleAtBaseLevel`; 6. `isLimitOfLevels`; 7. `levelwiseExtension`;
8. `levelThreeIso` (+ `levelThreeIso_over`); 9. `witness` (+ `witness_mem`);
10. `witness_moves`.

`model_surjective` and `model_flat` are gone, as theorems.  The endpoint
`actualModularPrimeToPICM_ofTower` takes exactly these ten clauses and produces
the same `ModularPrimeToPICM p hp` carrier as before.

K-CERT is therefore **not** complete: the target of "one deep theorem boundary"
is not reached, and the honest count is ten.
