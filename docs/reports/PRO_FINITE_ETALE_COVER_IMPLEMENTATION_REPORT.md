# Pro-finite-étale covers — implementation report

Target M / Scheme 2: *an actual pro-finite-étale cover carrier*, run after
Target M / Scheme 1 (scheme normalization).
New files only.  No Hodge, Preabelian, Shimura or AE.3 file was touched.

## 0. Files added

| file | content |
|---|---|
| `RequestProject/Concrete/FiniteEtaleTower.lean` | the actual finite-level étale tower over a base scheme, its diagram in `Scheme` and in `Over Y`, one-stage and constant towers, base change, postcomposition with an étale cover of the base, the tower above a fixed level, reindexing and cofinality |
| `RequestProject/Conditional/VasiuProEtaleCover.lean` | realization of a tower as an actual limit, `VasiuProEtaleCoverData` / `IsVasiuProEtaleCover`, the stability theorems, the affine effectivity theorem, the example and the non-example |

No other file was modified.  Both modules are independent of Job C
(`CorrectedPreabelianTransferSourceData.lean`) — they import only Mathlib
(`FiniteEtaleTower`) resp. Mathlib and `FiniteEtaleTower`
(`VasiuProEtaleCover`).

## 1. Source semantics — what Vasiu / GST actually mean

Read from the primary sources in this repository, not paraphrased from modern
literature.

* **GST, `ST.tex` §8.2.3 (proof).**  "Let `H^(p)` be a compact, open subgroup of
  `G_ℚ(𝔸_f^(p))` such that `𝓝` is a pro-étale cover of `𝓝/H^(p)` and the
  `O_(v)`-scheme `𝓝/H^(p)` is of finite type"; "`𝓝₁/H₁^(p)` is an étale cover of
  `𝓝/H^(p)`"; "if `H₁'^(p)` is a compact open subgroup of `H₁^(p)`, then the
  natural **epimorphism** `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an **étale cover**"; and
  "from the last two sentences and the fact that `𝓝₁` is a pro-étale cover of
  `𝓝`, we get that `𝓝₁` is a pro-étale cover of `𝓝₁/H₁^(p)`".
* **GST, `ST.tex` §8.2.4.**  "the normalization of `𝓜_{O_(v₂)}` in
  `Sh(G_{2,ℚ},X₂)/H_{2p}` is (i) a pro-étale cover of an open closed subscheme
  of `𝓜_{O_(v₂)}`"; "As `𝓜₁` is a pro-étale cover of `𝓜` …".
* **Va3, 2.9 Warning.**  the corresponding morphism of Shimura varieties is
  "not finite, being just **pro-finite**".
* **Va3, 2.11.**  "`H` is called smooth for `(G,X)` if it is compact and if
  `Sh(G,X)` is a pro-étale cover of `Sh_H(G,X)`" — the levels are the compact
  open subgroups, ordered by inclusion, hence a **directed (cofiltered)** index
  set.
* **Va3, 3.2.2 4) C).**  The proof of the pro-étale statement is run by
  exhausting the cover with its finite levels: "there is an étale cover
  `q₂ : Y₂ → Y` … such that `q` **factors through** `q₂`".
* **Va3, 3.2.2 1) and 3.2.14 (line 2144).**  "for any **projective limit** `Z`
  of smooth schemes of finite type over `O` having **étale transition**
  `O`-morphisms …"; "`𝓜₁/H_i` is a projective limit of schemes of the form
  `𝓜₁/T` with `T` an open subgroup of `K₀`".

**Conclusion actually used.**  A pro-étale cover in the source is: an inverse
limit of a *cofiltered (directed)* system of *finite-level* schemes, each of
them an **étale cover** (surjective étale) of the base, with transition
morphisms that are again étale **epimorphisms**, the limit morphism itself
being surjective.  Galois/deck-group structure is *not* part of the definition
(GST uses "pro-finite Galois cover" separately, for the complex-analytic
statement in the proof of Cor. 8.2.3), so it is **not** built into the
definition here.  No modern pro-étale-site definition was substituted.

## 2. The actual tower

`VasiuICM.ProEtale.FiniteEtaleTower Y` — every field is actual:

| field | content |
|---|---|
| `Level`, `levelPreorder`, `levelNonempty`, `levelDirected` | an actual nonempty **directed preorder** of levels |
| `obj : Level → Scheme` | actual schemes |
| `toBase : ∀ i, obj i ⟶ Y` | actual morphisms to the actual base |
| `toBase_etale`, `toBase_surjective` | actual `AlgebraicGeometry.Etale`, actual `AlgebraicGeometry.Surjective` |
| `transition : i ≤ j → obj j ⟶ obj i` | actual transition morphisms |
| `transition_surjective` | actual surjectivity ("epimorphism", GST §8.2.3) |
| `transition_over`, `transition_id`, `transition_comp` | actual equalities of actual morphisms (functoriality and compatibility over the base) |

Derived, not assumed: `FiniteEtaleTower.transition_etale` — étaleness of the
transitions follows from étaleness of the two structure morphisms by Mathlib's
cancellation property (`MorphismProperty.of_postcomp` for `Etale`).

Also actual: `diagram : Levelᵒᵖ ⥤ Scheme` and `overDiagram : Levelᵒᵖ ⥤ Over Y`
(the tower *is* a cofiltered diagram), and the instances
`IsCofiltered Levelᵒᵖ`, `IsConnected Levelᵒᵖ`.

Constructions: `ofCover` (a single étale cover as a one-stage tower),
`constTower` (an arbitrary directed level set, constant), `id`, `baseChange`
(actual `Limits.pullback` level-wise), `postcompose` (absorb an étale cover of
the base), `above i₀` (the levels finer than `i₀`, as a tower over `X_{i₀}`),
`reindex` along a monotone map.

## 3. The actual limit object

Pinned Mathlib has **no** cofiltered limits of schemes in general, and none is
faked.  Instead:

* the tower is a diagram in `Over Y`, so an apex automatically carries its
  actual structure morphism to `Y` — no "independent of the level" fudge;
* `ProEtaleRealization T` carries an actual `Cone T.overDiagram`, an actual
  `IsLimit`, and actual `Surjective` for the apex's structure morphism.  It is
  the single, explicitly indexed effectivity datum;
* the **affine case is proved, not assumed**:
  `hasLimit_diagram_of_affine` constructs the limit of a tower of affine
  schemes as the actual `Spec` of the actual colimit of the coordinate rings
  (`Scheme.Spec` is an actual right adjoint, hence actually preserves limits;
  the diagram of affine schemes is actually isomorphic to `Spec` of the ring
  diagram via `Scheme.isoSpec` and `toSpecΓ_naturality`).  Combined with
  `hasLimit_overDiagram_of_hasLimit_diagram` (`Over.forget` actually *creates*
  connected limits and the index category of a tower is actually connected),
  `affineRealization` produces a realization from surjectivity alone;
* accessors and finite-level projection compatibility are proved:
  `carrier`, `structureMorphism`, `proj i`, `proj_toBase`
  (`proj i ≫ toBase i = structureMorphism`), `proj_transition`
  (`proj j ≫ transition h = proj i`).

## 4. The pro-finite-étale property

```lean
structure VasiuProEtaleCoverData (f : X ⟶ Y) where
  tower        : FiniteEtaleTower Y
  realization  : ProEtaleRealization tower
  iso          : X ≅ realization.carrier
  iso_hom_structureMorphism : iso.hom ≫ realization.structureMorphism = f

def IsVasiuProEtaleCover (f : X ⟶ Y) : Prop := Nonempty (VasiuProEtaleCoverData f)
```

Its content is the actual tower plus the actual limit realization; it is not a
free predicate, and it is not `True` in disguise (see §6).

## 5. Theorems proved

| theorem | statement |
|---|---|
| `FiniteEtaleTower.transition_etale` | transitions are actually étale (derived) |
| `IsVasiuProEtaleCover.surjective` | a Vasiu pro-étale cover is an actual surjection |
| `VasiuProEtaleCoverData.exists_level_factorization` | `f` actually factors through every finite level (Va3 3.2.2 4) C)) |
| `isVasiuProEtaleCover_of_etale_surjective` | **finite étale cover ⇒ one-stage pro-cover** |
| `isVasiuProEtaleCover_id` | identity cover |
| `isVasiuProEtaleCover_toBase`, `isVasiuProEtaleCover_transition` | every level and every transition of a tower is itself a pro-étale cover |
| `IsVasiuProEtaleCover.postcompose` | **composition** with an actual étale cover of the base (GST §8.2.3) |
| `IsVasiuProEtaleCover.of_isPullback` | **base change** along an arbitrary actual pullback square (GST §8.2.4) |
| `FiniteEtaleTower.reindexFunctor_initial`, `ProEtaleRealization.reindex` | **cofinal reindexing**: cofinal monotone reindexing is initial, and the realization transports |
| `isVasiuProEtaleCover_proj` (`ProEtaleRealization.above`) | **`X` is a pro-étale cover of each finite level `X_{i₀}`** — the exact GST §8.2.3 statement "`𝓝₁` is a pro-étale cover of `𝓝₁/H₁^(p)`" |
| `hasLimit_spec_comp`, `hasLimit_diagram_of_affine`, `hasLimit_overDiagram_of_hasLimit_diagram`, `affineRealization` | affine effectivity |
| `ProEtaleRealization.proj_toBase`, `proj_transition` | finite-level projection compatibility |

Honest hypotheses (genuine mathematics, not formalization gaps):

* existence of the limit for a *non-affine* tower (`ProEtaleRealization.cone` /
  `isLimit`);  in the source this is supplied by quasi-projectivity and
  [Mu1, p. 112];
* surjectivity of the limit structure morphism, and surjectivity of the
  projection onto a chosen finite level in `isVasiuProEtaleCover_proj` — in the
  source these come from the classical purity theorem
  ([Gr2, Exp. X, Thm. 3.4 (i)], used in the proof of GST Cor. 8.2.3);
* **not** proved: composition of *two* pro-étale covers `X → Y → Z` where both
  are pro-étale of infinite level.  It is not needed for GST §8.2.3–§8.2.4,
  where the second morphism is always an actual étale cover; that case is
  `IsVasiuProEtaleCover.postcompose`.

## 6. Nontriviality

* Inhabited: `isVasiuProEtaleCover_specZ_id` (identity of `Spec ℤ`) and
  `isVasiuProEtaleCover_specZ_natTower`, the same morphism realized along an
  actually infinite `ℕ`-indexed directed tower — an actual limit cone over an
  actual infinite cofiltered index category, not a one-object degenerate case.
* Non-example: `not_isVasiuProEtaleCover_emptyTo` — the actual morphism from
  the actual empty scheme to `Spec ℤ` provably **cannot** carry the structure,
  because a Vasiu pro-étale cover is actually surjective while `Spec ℤ` is
  actually nonempty.  Hence `IsVasiuProEtaleCover` is not the trivially true
  predicate, and the surjectivity requirement is load-bearing.

## 7. What Job C can later delete

Job C (`RequestProject/Conditional/CorrectedPreabelianTransferSourceData.lean`)
was **not** edited in this round; this section is a migration note.

* The field

  ```lean
  ModelGeometryBoundary.IsProEtaleCover : {X Y : Scheme.{0}} → (X ⟶ Y) → Prop
  ```

  **can be deleted outright**.  Every occurrence of `B.IsProEtaleCover f` can
  be replaced by `VasiuICM.ProEtale.IsVasiuProEtaleCover f`, which is a
  definition with actual scheme-theoretic content and the same indexing (a bare
  morphism of schemes).
* The companion field

  ```lean
  proEtale_of_etale_surjective : ∀ {X Y} (f : X ⟶ Y), Etale f → Surjective f → IsProEtaleCover f
  ```

  **can be deleted as well**: it is now the theorem
  `isVasiuProEtaleCover_of_etale_surjective`.  With it disappears the need to
  *demand* honesty of the boundary at this point.
* `CorrectedPreabelianTransferData.tower_transition_proEtale` (Job C's
  derivation that the tower's transitions are pro-étale covers, which currently
  takes surjectivity as an extra argument) becomes the theorem
  `isVasiuProEtaleCover_transition`, provided the tower carries surjectivity of
  its transitions.  Job C's `FiniteLevelTower` currently has
  `transition_etale` but **no** surjectivity field; migrating it to
  `VasiuICM.ProEtale.FiniteEtaleTower` (which additionally requires
  `toBase_etale`, `toBase_surjective`, `transition_surjective` and the
  functoriality equalities `transition_id` / `transition_comp`) supplies that
  and makes `transition_etale` a theorem rather than a field.
* The toy interpretation in `RepresentedPreabelianTransferModel.geometryBoundary`,

  ```lean
  IsProEtaleCover := fun f => Etale f ∧ Surjective f
  ```

  can be dropped: with the definition of this round, "étale surjective ⇒
  pro-étale" is a theorem, and the anti-vacuity check
  `RepresentedPreabelianTransferModel.geometryBoundary_isProEtaleCover_not_trivial`
  is subsumed by
  `not_isVasiuProEtaleCover_emptyTo`.
* What Job C would still have to supply after the migration (and could not get
  for free before either) is, for each place where it *asserts* pro-étaleness of
  a specific morphism, the actual tower and the actual limit — i.e. exactly the
  mathematical content that GST §8.2.3–§8.2.4 proves.  The remaining two fields
  of `ModelGeometryBoundary` (`IsNormalizationOfIn`, `IsIntegralCanonicalModel`)
  are untouched by this round; the first is addressed by the previous round
  (`SCHEME_NORMALIZATION_IMPLEMENTATION_REPORT.md`).

## 8. Verification performed

* `lake build RequestProject.Concrete.FiniteEtaleTower` — succeeds;
* `lake build RequestProject.Conditional.VasiuProEtaleCover` — succeeds;
* `lake env lean` on both files — no errors, no warnings;
* forbidden-construct scan on both new files: no `sorry`, no `admit`, no
  `axiom`, no `implemented_by`, no `native_decide`;
* `#print axioms` on `isVasiuProEtaleCover_of_etale_surjective`,
  `IsVasiuProEtaleCover.of_isPullback`, `IsVasiuProEtaleCover.postcompose`,
  `isVasiuProEtaleCover_proj`, `hasLimit_diagram_of_affine`,
  `affineRealization`, `isVasiuProEtaleCover_specZ_natTower`,
  `isVasiuProEtaleCover_transition`, `not_isVasiuProEtaleCover_emptyTo`,
  `IsVasiuProEtaleCover.surjective`, `ProEtaleRealization.reindex`: only
  `propext`, `Classical.choice`, `Quot.sound`.

Focused builds only; no full `lake build`, no gate scripts, and no consumer
file (`CorrectedPreabelianTransferSourceData`, Hodge, Shimura, AE.3) was
touched.

## 9. Exact Mathlib APIs used

`AlgebraicGeometry.Etale`, `AlgebraicGeometry.Surjective`,
`MorphismProperty.of_postcomp`, `MorphismProperty.pullback_snd`,
`MorphismProperty.pullback_map`, `Limits.pullback`, `pullback.lift`,
`pullback.hom_ext`, `IsPullback`, `IsPullback.paste_horiz`,
`IsPullback.of_horiz_isIso`, `IsPullback.isoPullback`,
`CategoryTheory.Over`, `Over.mk`, `Over.homMk`, `Over.w`, `Over.forget`
(creates and preserves connected limits), `Over.pullback`,
`Over.mapPullbackAdj`, `Adjunction.rightAdjoint_preservesLimits`,
`Over.map`, `isLimitOfPreserves`, `isLimitOfReflects`, `IsLimit.ofIsoLimit`,
`Cones.ext`, `Cone.whisker`, `Functor.Initial.isLimitWhiskerEquiv`,
`Functor.final_of_exists_of_isFiltered`, `Functor.initial_op_of_final`,
`IsCofiltered.isConnected`, `Limits.coneOfDiagramInitial`,
`Limits.limitOfDiagramInitial`, `IsInitial.ofUniqueHom`,
`Limits.constCone`, `Limits.isLimitConstCone`, `hasLimit_of_created`,
`hasLimit_of_iso`, `Scheme.Spec`, `Scheme.Γ`, `Scheme.isoSpec`,
`Scheme.toSpecΓ_naturality`, `Scheme.emptyTo`.
