> **Historical conditional implementation report.** “Target M complete” below
> means only the report's former Scheme-4 interface criterion. It is not M1
> completion under Revision 5 and supplies no actual modular spine input.

# Prime-to-`p` Hecke action and finite-level integral models

**Target M — Scheme 4.**  Two new modules:

* `RequestProject/Conditional/FiniteLevelIntegralModels.lean` (namespace `VasiuICM.FiniteLevel`)
* `RequestProject/Conditional/HeckeEquivariantICM.lean` (namespace `VasiuICM.HeckeICM`)

Focused verification:

```
lake build RequestProject.Conditional.FiniteLevelIntegralModels
lake build RequestProject.Conditional.HeckeEquivariantICM
```

Both build with no errors and no warnings.  Neither file contains `sorry`, `admit`, `axiom`
or `@[implemented_by]`.  All principal declarations verify with only
`propext`, `Classical.choice`, `Quot.sound`.

Nothing outside these two files was modified.  In particular
`RequestProject/Conditional/IntegralCanonicalModelGeometry.lean`,
`RequestProject/Conditional/SchemeNormalization.lean` and
`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` are consumed
read-only, and no AE.3 / Shimura-datum / reflex-field / Hodge-cover file was touched.

---

## 1. The exact source clauses, as read from the sources

| ingredient | exact source clause |
|---|---|
| acting group | [Va3, 3.2.3 1)] "a faithfully flat scheme `𝓜` over `O` together with a `G(𝔸_f^p)`-continuous action and a `G(𝔸_f^p)`-equivariant isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`".  [Va3, §1.2, p. 379] "a continuous right action (in the sense of [De2, 2.7.1]) of `G(𝔸_f^p)`". |
| ambient hypotheses on the group | [Va3, §2.1, p. 670] "a continuous action of a *totally discontinuous locally compact* group on a scheme `S` is always in the sense of [De2, 2.7.1] and is a right action". |
| action domain | the integral model `𝓜` over `O`; the action is by `O`-automorphisms (it descends to the quotients `𝓜/H` and commutes with `𝓜 → Spec O`). |
| continuity | [De2, 2.7.1]: `S = lim_H S/H` over the compact open `H`; in particular the quotients `S/H` exist.  Vasiu uses continuity only through the finite-level quotients (see the *continuity audit* below). |
| compact open levels | [Va3, 3.2.3 2)] "a compact open subgroup `H₀` of `G(𝔸_f^p)`"; [Va3, 3.2.3.1 0)] "for 2) and 2′) of 3.2.3 we do need to assume that `H` is also open". |
| quotient existence | [Va3, 3.2.3 2)] uses `𝓜/H₂ → 𝓜/H₁` for all compact opens `H₂ ⊂ H₁ ⊂ H₀`; [GST, 8.2.3] "It is easy to see that the quotient `𝓝₁/H₁^(p)` of `𝓝₁` by `H₁^(p)` exists". |
| finite type | [Va3, 3.2.3 2)] "between smooth schemes … of finite type over `O`"; [GST, 8.2.3] "the `O_(v)`-scheme `𝓝/H^(p)` is of finite type". |
| étaleness | [Va3, 3.2.3 2)] "the natural morphism `𝓜/H₂ → 𝓜/H₁` is a **finite étale** morphism"; [GST, 8.2.3] "the natural epimorphism `𝓝₁/H₁′^(p) → 𝓝₁/H₁^(p)` is an **étale cover**". |
| pro-étaleness | [Va3, 3.2.3 2)] "in other words, there is a compact open subgroup `H₀` … such that `𝓜` is a pro-étale cover of the smooth scheme `𝓜/H₀` of finite type over `O_(v)`". |
| compatibility of transitions | the morphisms of [Va3, 3.2.3 2)] are the *natural* ones induced by the action, hence compatible with the projections `𝓜 → 𝓜/H`. |
| equivariance of morphisms | [Va3, 3.2.3 1′)] "a `G(𝔸_f^p)`-equivariant `O₁`-morphism `𝓜 → 𝓜₁`, whose restriction to generic fibres is the natural `L₁`-morphism". |
| uniqueness | [Va3, 3.2.4] "uniquely determined up to a unique isomorphism". |

No adèlic formalism beyond this was imported.

---

## 2. Constructed (actual mathematics)

### The prime-to-`p` level group and its levels

* The acting group is an **actual** topological group: `Group`, `TopologicalSpace`,
  `IsTopologicalGroup`, and — as the source demands — `LocallyCompactSpace` and
  `TotallyDisconnectedSpace`.  There is no `HeckeGroup : Type` carrier.
* `CompactOpenSubgroup Γ` — an **actual** `Subgroup Γ` carrying the **actual** conditions
  `IsCompact` and `IsOpen` on its **actual** underlying set.  There is no
  `IsCompactOpen : Prop`.
  * `CompactOpenSubgroup.isClosed` — proved (an open subgroup is closed).
  * `CompactOpenSubgroup.inf`, `inf_le_left`, `inf_le_right` — **proved**: levels are closed
    under intersection.  This is what makes the level index directed, and it is a theorem, not
    an assumption.
  * `CompactOpenSubgroup.top`, `.bot` — levels in the compact / discrete cases.

### The action

* `AutOver f := Aut (Over.mk f)` — Mathlib's **actual** automorphism group of the model in the
  **actual** category of schemes over `Spec O`.  `AutOver.toHom_over` is the actual equation
  `γ ≫ f = f`.
* `HeckeAction Γ f := Γ →* AutOver f` — the action is an **actual monoid homomorphism** into
  actual scheme automorphisms.  There is no `ActsOnModel : Prop`.
  (Vasiu's right action is recorded as the equivalent left action.)
* `genericAut f : AutOver f →* AutOver (genericFibreStruct f)` — the **actual** induced action
  on the **actual** generic fibre, obtained from Mathlib's **actual** base-change functor
  `Over (Spec O) ⥤ Over (Spec K)`.  `genericAut_toHom` identifies it with the geometric core's
  functorial `genericFibreMap`.
* `conjAut`, `inducedGenericAction`, `inducedGenericAction_equivariant`,
  `eq_inducedGenericAction` — the generic action is *transported* along the generic-fibre
  identification, equivariance is a **theorem**, and any generic action making the
  identification equivariant **equals** the induced one.

### Finite-level quotients

* `IsFiniteLevelQuotient ρ H π` — the **actual** universal property: `π` is `H`-invariant and
  every `H`-invariant morphism out of `𝓜` factors **uniquely** through `π`.
* Derived from it, not assumed:
  * `IsFiniteLevelQuotient.hom_ext` — the projection is an epimorphism;
  * `IsFiniteLevelQuotient.structMor`, `proj_structMor` — the **structure morphism**
    `𝓜/H ⟶ Spec O`;
  * `FiniteLevelQuotient.comparison`, `existsUnique_comparison`, `comparisonIso`,
    `structMor_of_comparison` — **uniqueness of the quotient** up to a unique isomorphism over
    the base.
* `FiniteLevelSystem ρ` — a quotient for every actual compact open level.
  * `transition`, `proj_transition`, `transition_structMor`, `transition_refl`,
    `transition_comp` — the **actual transition morphisms are constructed** from the universal
    property, are compatible with the projections and the structure morphisms, and are
    functorial.  All proved.

### Finite type / étaleness

* `IsSmoothLevelTower D H₀` is [Va3, 3.2.3 2)] verbatim, with Mathlib's **actual** properties:
  `AlgebraicGeometry.Smooth`, `AlgebraicGeometry.LocallyOfFiniteType`,
  `AlgebraicGeometry.QuasiCompact` (together: of finite type),
  `AlgebraicGeometry.Etale`, `AlgebraicGeometry.IsFinite`,
  `AlgebraicGeometry.Surjective`.  No free predicate replaces any of these.
* `IsSmoothLevelTower.transition_comp_etale`, `transition_comp_finite`,
  `transition_trans_etale` — composites of transitions are finite étale, **derived** from
  Mathlib's stability results.

### Bridge to the pro-étale formulation

* `finiteEtaleTowerBelow` — the levels contained in `H₀`, ordered by reverse inclusion,
  assembled into the project's **actual** `FiniteEtaleTower` over `𝓜/H₀`.  Directedness is the
  proved closure of levels under intersection.  This subsumes the generic finite-level tower
  carrier of the earlier preabelian package: the objects here really are quotients of an actual
  model by actual compact open subgroups.
* `IsProEtaleAtBaseLevel` — [Va3, 3.2.3 2)] in its pro-étale form, using the project's actual
  `VasiuICM.ProEtale.IsVasiuProEtaleCover` (an actual inverse limit of actual finite étale
  covers).  Verified for the constructed example.

### The Hecke-equivariant integral canonical model

* `EquivariantIntegralCanonicalModelData` **consumes** `IntegralCanonicalModelData` from
  Scheme 3 in a single field `core` and adds only the prime-to-`p` layer.  The extension
  property, smoothness, generic fibre and uniqueness fields are **not** duplicated.
* Accessors and derived results: `transition_etale`, `transition_isFinite`, `quotient_smooth`,
  `quotient_finiteType`, `projection_quotientStructure`, `projection_transition`,
  `genericAction_eq`.

### Uniqueness with the action (the M-level payoff)

* `icm_comparison_equivariant` — **proved**: if two integral canonical models of the same
  generic variety carry prime-to-`p` actions inducing the *same* action on the generic variety,
  then any `O`-morphism realizing the generic comparison intertwines the two actions.  The
  proof is the source argument: `Φ ∘ ρ₁(γ)` and `ρ₂(γ) ∘ Φ` are `O`-morphisms out of the
  healthy regular scheme `M₁` agreeing on generic fibres, so the uniqueness half of the
  extension property [Va3, 3.2.3 3)] forces them equal.
* `equivariant_icm_uniquely_isomorphic` — **proved**: the isomorphism of [Va3, 3.2.4] exists,
  restricts to the prescribed generic-fibre identifications, and is automatically Hecke
  equivariant.
* `isFiniteLevelQuotient_of_equivariant_iso` — **proved**: an equivariant isomorphism of models
  carries quotients by a level to quotients by the same level, so the two finite-level towers
  are canonically identified.

### Base change of action and levels

* `baseChangeAut`, `heckeBaseChange` — the action base changes along an **actual** morphism of
  arithmetic bases, as an actual monoid homomorphism.
* `baseChangeAut_invariant` — level-invariance (hence the finite-level projections) base
  changes.
* `baseChange_transition_comm` — the transition triangles base change.
  (The full descent theorem of Scheme 5 is *not* attempted here.)

### Nonvacuity

* `quotientOfTrivialAction`, `quotientBot` — **actual constructions** of finite-level quotients
  with the full universal property: the quotient by a level acting trivially, and the quotient
  by the trivial level for an *arbitrary* action.
* `trivialSystem`, `isSmoothLevelTower_trivialSystem` — an actual smooth level tower.
* `algAutAction` — an **actual nontrivial family of actions**: every group of `O`-algebra
  automorphisms of `R` acts by actual scheme automorphisms of `Spec R` over `Spec O`
  (`(R ≃ₐ[O] R) →* AutOver (affineModel O R)`, with the monoid-homomorphism laws proved).
* `trivialEquivariantICM` — an actual `EquivariantIntegralCanonicalModelData` over the actual
  discrete valuation ring `ℤ_[5]`, with `isProEtaleAtBaseLevel_trivial`.

---

## 3. Continuity audit

[Va3, 3.2.3 1)] requires a `G(𝔸_f^p)`-*continuous* action, in the sense of [De2, 2.7.1] fixed
at [Va3, §2.1, p. 670].  Deligne's condition says that the scheme is the inverse limit of its
quotients by the compact open subgroups — in particular that **those quotients exist**.

Where Vasiu actually *uses* continuity:

* [Va3, 3.2.3 2)], [Va3, 3.2.3.2] — existence of `𝓜/H₀` and the pro-étale cover property;
* [Va3, 3.2.3.1 2)], [Va3, 3.4.1] — separatedness / finite type of `𝓜/H₀`;
* [Va3, 3.4.5] ("cf. the definition of a continuous action") — `𝓜/H₀` is the quotient of
  `𝓜/H̃₀` by the finite group `H₀/H̃₀`.

All of these are statements about finite-level quotients.  Accordingly there is **no** detached
`IsContinuousAction : Prop` anywhere.  Continuity is recorded exactly where the source uses it:
as the actual existence of the actual quotients, each with its actual universal property, over
the actual compact open levels of the actual topological group, with the ambient
"totally discontinuous locally compact" hypotheses carried as Mathlib's actual
`TotallyDisconnectedSpace` and `LocallyCompactSpace`.

---

## 4. Actual Mathlib properties used

`AlgebraicGeometry.Smooth`, `AlgebraicGeometry.Etale`, `AlgebraicGeometry.IsFinite`,
`AlgebraicGeometry.LocallyOfFiniteType`, `AlgebraicGeometry.QuasiCompact`,
`AlgebraicGeometry.Surjective`, `AlgebraicGeometry.Spec` and `Spec.map`,
`CategoryTheory.Over` / `Over.pullback` / `Functor.mapAut` / `Aut.autMulEquivOfIso`,
`Subgroup`, `IsTopologicalGroup`, `LocallyCompactSpace`, `TotallyDisconnectedSpace`,
`IsCompact`, `IsOpen`, `AlgEquiv`.

---

## 5. External boundaries (unchanged in kind, isolated in one place each)

1. **Existence of the quotient scheme `𝓜/H`.**  Pinned Mathlib has no quotients of schemes by
   (pro)finite groups.  This is isolated in the single carrier `FiniteLevelQuotient`, which can
   only be produced *together with* its universal property `IsFiniteLevelQuotient`.  The caller
   cannot hand over an arbitrary scheme: the structure morphism, the transitions, their
   functoriality and the uniqueness of the quotient are all derived from the universal
   property.  Constructed cases: trivially acting level, trivial level.
2. **Which topological group is `G(𝔸_f^p)`.**  Pinned Mathlib has no adelic points of a general
   linear algebraic group.  The acting group is therefore an arbitrary actual topological group
   with exactly the actual properties the source assumes.  Nothing about the action, the
   levels, the quotients or the uniqueness theorem depends on the specific group.
3. **Healthy regular test schemes** — inherited unchanged from the geometric core of Scheme 3
   (`HealthyRegularTestClass`); no new boundary was added here.

---

## 6. What remains for Scheme 5

* Descent of the equivariant integral canonical model along étale / faithfully flat extensions
  of the arithmetic base ([Va3, 3.2.13], [Va3, 3.1.3.1], [GST, 8.2.4]); this round proves only
  the cheap functoriality statements (`baseChangeAut_invariant`,
  `baseChange_transition_comm`).
* Effectivity of the descent datum and the identification `𝓜_O/H = (𝓜/H)_O`.
* Wiring the equivariant carrier into
  `RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean` (untouched this
  round, as instructed), replacing its generic `FiniteLevelTower` by
  `FiniteLevelSystem` + `IsSmoothLevelTower`.
* An actual construction of quotients of schemes by finite groups (invariant rings in the
  affine case, then glueing), which would discharge boundary 1 above in the cases the source
  needs.
* Identification of the generic fibre with an actual Shimura variety — deliberately out of
  scope here, and being handled elsewhere.

---

## 7. Status

* **H = closed.**
* **Target M / Hecke-equivariant ICM = complete** in the sense of the Scheme-4 completion
  standard: the acting group is an actual topological group; the action is an actual
  homomorphism into actual scheme automorphisms over the base; generic-fibre compatibility is
  actual (and the generic action is proved to be determined); levels are actual subgroup
  objects, proved closed under intersection; quotients are produced by one sharply typed
  carrier that always carries its universal property, and are constructed outright in the
  degenerate cases; transition morphisms are actual and constructed, not assumed; étaleness,
  finiteness, smoothness and finite type are Mathlib's actual notions; the Scheme-3 geometric
  core is reused rather than duplicated; equivariant uniqueness is actually proved; and the
  focused builds pass.
