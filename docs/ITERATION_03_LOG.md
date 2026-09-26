# Iteration 3 log

Started 2026-09-25 after the external review of iteration 2.  The review asked for:

* packaging `Spec(LevelNine)` as a scheme over the integral level-three model;
* a reusable step `3ⁿ → 3ⁿ⁺¹`, built without level-specific Kummer formulas and instantiated at
  `9 → 27`;
* relabelling the level-nine result as a **fibrewise modular interpretation**;
* quasi-compactness in the finite-level predicate before the corrected M1 signature is wired;
* the transfer and Hecke lanes.

This cycle closed the first three.  The last two were not touched.

## Scheme packaging

`Vasiu/StandardModularIntegralLevelNineScheme`: `levelNineScheme = Spec (LevelNine O)` with
`toLevelThree : levelNineScheme ⟶ StandardModularIntegralLevelThreeModel.scheme O`, which is étale,
finite and surjective (instances), and the composite `levelNineStructureMorphism`.

## Terminology

The level-nine theorem `fibre_levelNine` is a **fibrewise modular interpretation**: at each
field-valued point the fibre curve carries a level-nine basis lifting the level-three one.  It
does not compare `Y(9)` with the Shimura variety at level `K(9)`; that bridge remains part of
K-CERT.  The iteration-2 log and the module docstring now use this wording.

## The uniform trisection step

### Generic multiplication by three

* `Foundations/PolyNormalForm`: a verified polynomial normal-form engine.  It provides
  operations on nested coefficient lists, extensions by a monic relation, and soundness
  theorems into any commutative ring.  Identities are checked by `decide +kernel` and then
  transported (the engine replaces the ad hoc arithmetic of iteration 2).
* `Foundations/TripleFormulaChecks`: kernel checks of the three identities behind
  `3P = (N/ψ₃², Ω/ψ₃³)` on `y² + a₁xy + a₃y = x³` (47 s, 5.2 GB); `psi3` and `npoly` are
  explicit, and `omegaPoly` is a literal.
* `Foundations/TripleFormula`: chord–tangent glue for an arbitrary scaling `λ`, together with
  - `three_nsmul_scaled` and `three_nsmul_eq` (`3 • P = R` once the numerators match);
  - `D_ne_zero`.

### Trisecting an arbitrary point

Take any level-three curve (scaled so that `A₁ = 3α`, `A₃ = α³ − 1`, `λ = 3/f`,
`f³ = a₁³ − 27a₃`) and any affine point `R` with `y_R ≠ 0` and `R` not 2-torsion.  Two cube
roots then produce `P'` with `3P' = R`:

* `u³ = λ³y_R`;
* `t = λ²x_R/u`, so that `t³ = u³ + 3αut + α³ − 1`;
* `v³ = −ω L_ω² L_{ω²}`, where `L_ζ = t − ζu − αζ²`.

The proof factors `[3] = φ̂ ∘ φ` through the Vélu isogeny `φ` with kernel `⟨(0,0)⟩`.  The dual
`φ̂` has kernel `⟨φ(T₁)⟩`, where `x(T₁) = −(α² + α + 1)`, and is followed by the isomorphism
`u = 3, r = 6α², s = 3α, t = 4α³ − 13`:

* `φ(P') = Q' = (x_q, y_q)` is `v`-free, with `x_q = 3(u² + ut + t² + α(t − u))`.  The kernel
  checks for it are in `Vasiu/UniformTrisectionIsogenyChecks` (229 s, 12 GB peak).
* `φ̂(Q') = R` is a small ring identity on the cube-root curve (`xq_trisect`, `yq_trisect`).
* The generic identities are proved by `ring`, with no curve relation (`psi3_eq`, `npoly_eq`,
  `omega_eq` in `Vasiu/UniformTrisectionGeneric`).
* `ψ₃(P') ≠ 0` comes for free: `ψ₃(x) = 3x(m(x) + 3α²x²)`,
  `x_q + 3α² = 3 L_ω L_{ω²}`, and `L₁ L_ω L_{ω²} = −1`.
* `D(P') ≠ 0` comes from the slope check (`Vasiu/UniformTrisectionSlopeCheck`) and
  `D(R) ≠ 0`.

The field-level theorem is `UniformTrisection.three_nsmul_trisect`
(`Vasiu/UniformTrisection`).

Why not the direct route: evaluating `N(X')` and `Ω(X', Y')` in the tower costs products of
several hundred terms, and kernel evaluation of them ran out of memory (13.5 GB).  The chord
route `2P' + P'` needs `x(2P') ≠ x(P')`, whose norm is not a unit.  The isogeny factorisation
keeps every point-specific check small.

### The step as an algebra

`Vasiu/UniformTrisectionStep`: for any ring `B` with `3` and `Y_R` units and `ω ∈ B`,

`Tri = B[u]/(u³ − Y_R)[v]/(v³ − rad)`

has these properties:

* it is finite, free and étale, and surjective on spectra (`tri_*`);
* every field point carries a `P'` with `3P' = R` (`fibre_trisect`);
* `Tri2` (trisect `P`, then `Q`) has the same properties (`tri2_*`, `fibre_trisect2`).

`Foundations/IndependenceLift`: independence of order `3ᵏ⁺¹` lifts to order `3ᵏ⁺²` through
trisection.

### Instantiation at `9 → 27`

`Vasiu/StandardModularIntegralLevelTwentySeven` defines
`LevelTwentySeven = Tri2(P₉, Q₉)` over `Y(9)`, with `λ = 3/(3c − ω)` and `α = a₁λ/3`.

* It is étale, finite, free and surjective over `Y(9)` (`levelTwentySeven_*`).
* `fibre_levelTwentySeven`: at every field point there are `P₂₇` and `Q₂₇` with `3P₂₇ = P₉`
  and `3Q₂₇ = Q₉`, independent of order 27 (standard axioms only).
* The unit hypotheses are proved fibrewise (`isUnit_of_fibres`).  `y(P₉) = 0` would force
  `P₉ = (0,0)`, which is 3-torsion.  `D(P₉) = 0` would make `P₉` 2-torsion.  Both contradict
  independence of order nine.

The same construction applies verbatim at every level `3ⁿ ≥ 9`, because it uses only the three
open conditions above.  Stating the whole tower as a single recursive definition is not done.

### The recursive tower (follow-up)

* `Vasiu/UniformTrisectionTower`:
  - `TowerLevel` bundles a ring, a scaled level-three curve (`λ`, `a₁`, `a₃`, `α`, `ω`) and a
    basis `(P, Q)` whose `Y` and `D` are units; `TowerLevel.next` trisects both points with
    `Tri2`.
  - The new coordinates are the ring-level `xP`/`yP` of the step; `map_xP`/`map_yP` say that
    ring maps commute with them.
  - The unit conditions propagate by fibre arguments with no order input (`tri_units`):
    `y(P') = 0` forces `P' = (0,0)`, so `R = 3P' = 0`; `D(P') = 0` forces `R = P'`, so
    `D(R) = 0`.
  - `next_trisect`: at every field point, `3P' = P` and `3Q' = Q`.
  - `indep_next`, `indep_iterate`: fibrewise independence of order `3ᵏ⁺¹` propagates to
    `3ᵏ⁺¹⁺ⁿ`.
  - `next_etale`, `next_finite`, `next_free`, `next_comap_surjective`.
* `Vasiu/StandardModularIntegralTower`:
  - `levelNineTower R` is the Y(9) basis in the uniform scaling, with `D(P₉)`, `D(Q₉)` units
    by the fibrewise order-nine argument.
  - `tower R n` is `Y(3ⁿ⁺²)`.
  - `tower_indep`: at every field point the marked basis is independent of order `3ⁿ⁺²`.
  - Standard axioms only.

### Not done in this track

* Realisation of every level-27 structure over algebraically closed points (the analogue of
  `every_lift_realised`).  Injectivity is expected from explicit recovery of `(u, v)` from `P'`
  (via `N_ω`, `N_{ω²}` and the `L_ζ`), and surjectivity then follows by counting.
* Scheme packaging of the tower above level nine, and the comparison of `tower R n` with
  `LevelTwentySeven` at `n = 1`.
* The comparison of these covers with `Sh_{K(3ⁿ)}` (K-CERT).

### Elaboration fix (follow-up)

The level-27 fibre theorem first failed to elaborate, and the level-27 module's `.olean` write
hung.  Bisection showed the cost was not the size of the dependent statement: even a bare
specialisation of `fibre_trisect2` to the `Y(9)` ring hung.  The cause was abbreviation
transparency.  `Tri`/`Tri2` were `abbrev`s of nested `AdjoinRoot` towers, so typeclass search and
defeq checks unfolded them.

Fix (`UniformTrisectionStep`): `Tri` and `Tri2` are now opaque `def`s over internal
`TriRaw`/`Tri2Raw`, with the instances registered once — `CommRing`, `Algebra (Tri1) (Tri)`,
`Algebra B (Tri)`, `IsScalarTower`, `Module.Finite`/`Free`, and for `Tri2` the
`Algebra B` instance built from the composite of the two canonical maps (`triMap`, `tri2Map`).
The remaining concrete-level costs (the `D ≠ 0` witnesses, and comparing `W a₁ a₃` with the
fibre curve) moved into lemmas stated for a generic point (`D_P9`, `D_Q9`,
`levelTwentySeven_of_trisect`).

Gates:
* the step module now checks in 14 s (before: 42 s);
* a bare specialisation of `fibre_trisect2` to `Y(9)` elaborates and writes its `.olean` in 8 s
  (before: hang);
* `StandardModularIntegralLevelTwentySeven`, including the fibre theorem, writes its `.olean`
  in 119 s (before: hang).

## Unchanged

* Quasi-compactness in the finite-level predicate.  It is still deferred; it should be fixed
  when the corrected M1 signature is wired.
* The transfer lane: relative normalization and `descendedStabilizerAction`.  The repository has a conditional implementation of the compact-level Remark 3.2.15 step under
  the old finite-level ICM witnesses (`Va3Remark3215CompactLevelOpenClosed` is parameterised by
  old `IsIntegralCanonicalModel` witnesses); the corrected level-consistent, source-faithful
  version remains open.  `CorrectedPreabelianTransferData` is not yet retyped.
* The Hecke lane.
* Roadmap gates: **0 / 17**.

## Estimate

The tower track now has a reusable, level-independent step with a fibrewise interpretation.  What
remains on it is the recursive packaging, the realisation of all lifts, and the connection to
the carrier and the adelic action.

For smooth-class M1 the estimate is unchanged at about **14–28 further cycles**, dominated by
K-CERT (the comparison with Shimura varieties), the extension-property arithmetic input
(Néron–Ogg–Šafarevič over general DVRs) and the Hecke lane.
