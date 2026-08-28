# ICM base change / descent / stability of the extension property

**Target M — Scheme 5.**  Base change, descent and stability of the extension property for
integral canonical models, following Vasiu, *Integral canonical models of Shimura varieties of
preabelian type* (`Va3_src/Va3_2003.tex`), §§3.2.2–3.2.13.

Everything below is *arithmetic-scheme geometry*.  Nothing in AE.3, in the reductive-group
theory, in the Shimura-datum construction or in the reflex-field construction was read or
modified in this round.

## 1. Files added

| File | Namespace | Content |
| --- | --- | --- |
| `RequestProject/Conditional/ICMBaseChangeCore.lean` | `VasiuICM.ICMBaseChange` | morphisms of arithmetic bases, base change of models and of morphisms of `O`-schemes, generic-fibre comparison, base change of the generic-fibre identification, Mathlib stability |
| `RequestProject/Conditional/ICMExtensionPropertyBaseChange.lean` | `VasiuICM.ICMBaseChange` | EP ascent, EP descent, ICM ascent/descent, uniqueness after descent, the completion/henselization boundary |
| `RequestProject/Conditional/ICMBaseChangeHecke.lean` | `VasiuICM.ICMBaseChange` | base change of the prime-to-`p` action, of level invariance, of quotient transitions; equivariant ICM base change |
| `RequestProject/Conditional/ICMBaseChangeNormalization.lean` | `VasiuICM.ICMBaseChange` | compatibility of the normalization of Scheme 1 with the arithmetic base change |

Consumed read-only: `IntegralCanonicalModelGeometry.lean` (Scheme 3),
`SchemeNormalization.lean` (Scheme 1), `FiniteLevelIntegralModels.lean` and
`HeckeEquivariantICM.lean` (Scheme 4).  No file of an earlier scheme was modified.

All four files build with no `sorry`; the principal theorems depend only on
`propext, Classical.choice, Quot.sound`.

Focused build:

```
lake build RequestProject.Conditional.ICMBaseChangeCore \
           RequestProject.Conditional.ICMExtensionPropertyBaseChange \
           RequestProject.Conditional.ICMBaseChangeHecke \
           RequestProject.Conditional.ICMBaseChangeNormalization
```

## 2. The standing data

* `ArithmeticBaseMap O O'` — Vasiu's `i_O : O ↪ O₁` as actual geometry: the actual morphism
  `Spec O' ⟶ Spec O`, the actual morphism `Spec K' ⟶ Spec K` on generic points
  (`K = Frac O`, `K' = Frac O'`), and the actual commutativity of the square.  Produced from a
  ring extension by `ArithmeticBaseMap.ofAlgebra`.
* `IsCartesian B` — the actual statement `Spec K' = Spec O' ×_{Spec O} Spec K`, i.e.
  `K' = O' ⊗_O K`.  This is the *only* arithmetic hypothesis used for the generic-fibre
  bookkeeping; it holds for a faithfully flat local extension of DVRs of the same index of
  ramification, which is the situation of [Va3, 3.2.3.3].
* `baseChangeModel B f`, `baseChangeStruct B f`, `baseChangeProj B f` — Vasiu's `Y_{O₁}`.
* `T : HealthyRegularTestClass O`, `T' : HealthyRegularTestClass O'` — the actual test classes
  of [Va3, 3.2.1 2)] (consumed from Scheme 3), and `HasExtensionProperty T f` the actual EP of
  [Va3, 3.2.3 3)].

## 3. The ASCENT / DESCENT matrix

Hypotheses are stated in full; `B : ArithmeticBaseMap O O'` throughout.

| | ASCENT (`O → O'`) | DESCENT (`O' → O`) |
| --- | --- | --- |
| **Smoothness** | `baseChange_smooth` — proved, no hypothesis on `B` (Mathlib base-change stability) | not formalized in this round; `descent_isICM` therefore takes `Smooth f` as an explicit hypothesis rather than descending it.  What *is* proved is the descent of surjectivity: `descent_surjective`, hypothesis `Surjective B.baseMap` |
| **Étale / flat / open & closed immersion / finite** | `baseChange_etale`, `baseChange_flat`, `baseChange_isOpenImmersion`, `baseChange_isClosedImmersion`, `baseChange_isFinite` — proved, no hypothesis on `B` | not needed in this round |
| **Generic fibre** | `genericFibreBaseChangeIso` — proved; hypothesis: **none beyond `B.compat`** (only the commutativity of the base square) | `genericFibreOverBase` — proved; hypothesis: `IsCartesian B` |
| **Generic-fibre identification** | `baseChangeGenericIso`, `baseChangeGenericIso_over` — proved; hypothesis: **none beyond `B.compat`**; no new identification datum | contained in the same isomorphism (it is an iso) |
| **EP** | `hasExtensionProperty_baseChange` — proved; hypotheses: `IsCartesian B` **and** `HealthyRegularBaseChangeTheorem T T' B` | `hasExtensionProperty_descent` — proved; hypotheses: `IsCartesian B`, `HealthyRegularBaseChangeTheorem T T' B` **and** `FaithfullyFlatMorphismDescent B` |
| **ICM** | `baseChange_isICM` — derived; hypotheses: `IsCartesian B`, `HealthyRegularBaseChangeTheorem T T' B` | `descent_isICM` — derived; hypotheses: `IsCartesian B`, `HealthyRegularBaseChangeTheorem T T' B`, `FaithfullyFlatMorphismDescent B`, `Smooth f`, and the prescribed generic-fibre identification `e.hom ≫ xK = genericFibreStruct f` |
| **Uniqueness after descent** | — | `icm_descended_uniquely_isomorphic` — derived from Scheme-3 uniqueness; same hypotheses as `descent_isICM` for the two models |
| **Hecke action** | `heckeBaseChangeOver`, `heckeBaseChangeOver_toHom_proj/_struct`, `baseChangeMap_invariant`, `baseChangeMap_triangle`, `genericFibreBaseChangeIso_equivariant`, `inducedGenericAction_baseChange` — proved, **no hypothesis on `B`**; `equivariant_baseChange_isICM` — derived, hypotheses `IsCartesian B` + `HealthyRegularBaseChangeTheorem T T' B` | the comparison `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}` exists and is unique (`existsUnique_quotientBaseChangeComparison`) with **no hypothesis on `B`**; it is an isomorphism exactly under `isIso_quotientBaseChangeComparison` (the base-changed projection is itself a quotient by the level).  No boundary was introduced. |
| **Normalization** | `normalizationBaseChangeComparison` with `normalizationBaseChangeComparison_nu` and `..._structureMorphism` — proved, **no hypothesis on `B`**; `isIso_normalizationBaseChangeComparison` — proved under `Smooth B.baseMap`, and `isIso_normalizationBaseChangeComparison_of_etale` under `Etale B.baseMap` | contained in the same isomorphism for smooth/étale `B`; no boundary was introduced |

No "base change works" claim occurs anywhere: every entry above is a named Lean declaration.

## 4. The external boundaries — exactly two, plus one narrow arithmetic one

### 4.1 `HealthyRegularBaseChangeTheorem T T' B` (test classes)

The *only* input about Vasiu's healthy regular schemes.  Its three clauses are literally the
two checks named in the proof of [Va3, 3.2.3.3] ("We just need to check that the class of
schemes involved in the definition of these extension properties is stable under pull backs
via `i_O`, and that any `O₁`-scheme belonging to such given class, as an `O`-scheme also
belongs to the given class"), plus the same stability for the double fibre product used in
descent:

* `restrict` — an `O'`-test scheme is an `O`-test scheme;
* `ascend` — the base change of an `O`-test scheme is an `O'`-test scheme;
* `doubleAscend` — the same for `Y_{O'} ×_Y Y_{O'}` over `O'`.

In the source `ascend` is [Va3, 3.2.2.1] (`O` henselian, `i_O` formally étale) resp.
[Va3, 3.2.2.3 A) 2)] (index of ramification one), and `restrict` is called trivial.

It is **not vacuous**: `healthyRegularBaseChange_smooth` proves it for the smooth test class
along any smooth base map, `healthyRegularBaseChange_etale` for any étale base map, and
`healthyRegularBaseChange_id` for the identity base map.

### 4.2 `FaithfullyFlatMorphismDescent B` (descent of morphisms of schemes)

Faithfully flat descent of *morphisms of schemes* is not available in the pinned library.  It
is isolated in one structure indexed by the actual cover, the actual morphisms and the actual
cocycle equality on the actual double fibre product:

```
flat : Flat B.baseMap
surjective : Surjective B.baseMap
descend : ∀ {Y Z} (fY : Y ⟶ baseScheme O) (g : baseChangeModel B fY ⟶ Z),
  pullback.fst (baseChangeProj B fY) (baseChangeProj B fY) ≫ g =
    pullback.snd (baseChangeProj B fY) (baseChangeProj B fY) ≫ g →
  ∃! v : Y ⟶ Z, baseChangeProj B fY ≫ v = g
```

**EP descent is not a field of it.**  `hasExtensionProperty_descent` is derived from it, and
even the cocycle equality that `descend` demands is *derived*, not assumed: it is obtained by
applying EP-uniqueness upstairs to the double fibre product `Y_{O'} ×_Y Y_{O'}` (this is what
`doubleAscend` is for).  This is the "use uniqueness to remove descent bookkeeping" of §7 of
the round.

### 4.3 `StrictHenselizationBaseChangeBoundary O T` (completion / henselization)

Pinned Mathlib has no construction of the (strict) henselization of a DVR.  The boundary
provides an actual base ring with `HenselianLocalRing`, an actual test class, an actual
arithmetic base map, `IsCartesian`, and the test-class base-change theorem — and nothing else:
no extension property, no statement about models, no descent.  `hasExtensionProperty` and
`isICM` for it are *derived* from the general theorems.  Nonvacuity: `padicHenselian`
(`ℤ_[p]` is a henselian local ring) and `trivialStrictHenselization` over `ℤ_[5]`.

## 5. Source lemma ledger

`P` = fully proved in Lean; `D` = derived from proved theorems plus a named boundary;
`B` = external boundary (with the boundary named).

| Source | Source statement (abridged) | Lean declaration | Status |
| --- | --- | --- | --- |
| [Va3, 3.2.3 1)] | an integral model is a faithfully flat `𝓜/O` with an isomorphism `𝓜_L ⥲ Sh_H(G,X)_L`; base changing the model base changes the identification | `genericFibreBaseChangeIso`, `baseChangeGenericIso`, `baseChangeGenericIso_over` | P |
| [Va3, 3.2.3 1)] | the identification is `G(𝔸_f^p)`-equivariant; the action is transported by base change | `heckeBaseChangeOver`, `genericFibreBaseChangeIso_equivariant`, `congrGenericBaseChange_equivariant`, `inducedGenericAction_baseChange` | P |
| [Va3, 3.2.3 2)] | quotients `𝓜/H^(p)` smooth of finite type, transitions finite étale | `baseChangeMap_invariant`, `baseChangeMap_triangle`, `existsUnique_quotientBaseChangeComparison`, `quotientBaseChangeComparison_structMor`, `isIso_quotientBaseChangeComparison`; stability by `baseChange_smooth`, `baseChange_etale`, `baseChange_isFinite` | P |
| [Va3, 3.2.3 3)] | definition of the EP | `HasExtensionProperty` (Scheme 3, consumed) | P |
| [Va3, 3.2.3 6)] | a smooth integral model over `O_(v)` with the EP is an integral canonical model | `IsIntegralCanonicalModel` (Scheme 3, consumed) | P |
| [Va3, 3.2.3.3 1)] | `Y/O` has WEP/SEP iff `Y_{O₁}` has it, for `i_O` faithfully flat of DVRs of the same index of ramification | not separately formalized: WEP/SEP are not part of the consumed Scheme-3 interface (only the EP is).  The ascent/descent argument is the one below, instantiated at whichever test class is supplied | — |
| [Va3, 3.2.3.3 2), "⇒"] | if `O` is henselian and `i_O` formally étale: `Y` has the EP ⟹ `Y_{O₁}` has it | `hasExtensionProperty_baseChange` (`IsCartesian B`, `HealthyRegularBaseChangeTheorem T T' B`) | P (given 4.1) |
| [Va3, 3.2.3.3 2), "⇐"] | … and conversely | `hasExtensionProperty_descent` (`IsCartesian B`, `HealthyRegularBaseChangeTheorem T T' B`, `FaithfullyFlatMorphismDescent B`) | D (given 4.1, 4.2) |
| [Va3, 3.2.3.3, proof] | "the class of schemes … is stable under pull backs via `i_O`" / "any `O₁`-scheme belonging to such given class, as an `O`-scheme also belongs to the given class" | `HealthyRegularBaseChangeTheorem.ascend` / `.restrict`; geometric half proved as `genericFibreOverBase` | B (4.1), the geometric half P |
| [Va3, 3.2.2.1] | `O` henselian, `O ↪ O₁` formally étale of DVRs: `Y_{O₁}` healthy regular iff `Y` is | `HealthyRegularBaseChangeTheorem` (`ascend` + `restrict`) | B (4.1) |
| [Va3, 3.2.2 4) B)] | for an étale cover `q : Y₁ → Y`, `Y₁` healthy iff `Y` is | proved for the smooth/étale test class: `healthyRegularBaseChange_smooth`, `healthyRegularBaseChange_etale` | P (for that class) |
| [Va3, 3.2.2.3 A) 2)] | `Y_{O₁}` is healthy regular (index of ramification one, `O` henselian) | `HealthyRegularBaseChangeTheorem.ascend` | B (4.1) |
| [Va3, 3.2.3.4] | expectation: henselian is unnecessary for `Spec O₁ → Spec O` étale | reflected in the formalization: nothing above assumes `O` henselian; the henselian/formally-étale hypotheses of the source sit **inside** 4.1, and 4.1 is *proved* for the smooth test class along any étale base map | P (for that class) |
| [Va3, 3.2.4] | an integral canonical model is unique up to a unique isomorphism | `icm_uniquely_isomorphic` (Scheme 3, consumed); after descent: `icm_descended_uniquely_isomorphic` | P / D |
| [Va3, 3.2.3 1′)] | morphisms of integral models are equivariant | `equivariant_icm_uniquely_isomorphic` (Scheme 4, consumed) | P |
| [Va3, 3.2.13] | an integral model over `W(k(v)‾)` descends to an integral model over an étale DVR extension `O_(v′)`; the descended model is a normalization, and its extension back is the original | descent half: `descent_isICM`, `icm_descended_uniquely_isomorphic`; normalization half: `normalizationBaseChangeComparison`, `isIso_normalizationBaseChangeComparison_of_etale` | D / P |
| [Va3, 3.2.13.1] | variants of descent over an arbitrary DVR `O` faithfully flat over `O_(v)` | the descent theorems are stated for an arbitrary `ArithmeticBaseMap` with `IsCartesian`, so this variance is built in | D |
| [Va3, 3.2.2 4) C)], [Va3, 3.2.2.1, proof] | passage to the completion / henselization / strict henselization of `O` | `StrictHenselizationBaseChangeBoundary` with derived `hasExtensionProperty` and `isICM` | B (4.3) |
| [Va3, proof of Prop. 3.4.1], [GST, 8.2] | the model is the normalization `ν : 𝓝 → 𝓜`; forming it commutes with the base change used there | `baseChangeNormalizationData`, `normalizationBaseChangeComparison`, `normalizationBaseChangeComparison_nu`, `isIso_normalizationBaseChangeComparison` (`Smooth B.baseMap`) | P |

## 6. What is *not* claimed

* Nothing asserts that Vasiu's healthy-regular class is stable under base change in general —
  only the smooth test class is proved stable (along smooth/étale base maps); the general case
  is boundary 4.1 and is indexed by actual test schemes.
* Nothing asserts general fpqc descent of morphisms of schemes; the descent used is boundary
  4.2 and is indexed by the actual cover, the actual morphisms and the actual cocycle.
* Nothing constructs the strict henselization of a DVR; boundary 4.3 supplies an actual base
  ring and nothing about models.
* Quotients are **not** claimed to commute with base change: only the canonical comparison
  `𝓜_{O'}/H ⟶ (𝓜/H)_{O'}` is constructed, together with a criterion for it to be an
  isomorphism.
* Normalization is **not** claimed to commute with an arbitrary base change: only with smooth
  (in particular étale) ones, which is Stacks 03GV and the case Vasiu and [GST, 8.2] use.
