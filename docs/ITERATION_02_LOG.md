# Iteration 2 log

Started 2026-09-24, after `docs/ITERATION_01_REVIEW_2026-09-24.md` and the external review of
the same day.  Plan: track 0 (housekeeping), track C (feasibility of a small modular
extension-property proof), then tracks A (component) and B (tower) in parallel.

## Track 0 — `Smooth` does not give finite type

Mathlib `Smooth` is *locally* of finite presentation; global finite type needs quasi-compactness
as well.  Audit of the corrected predicates:

* `ICMGeometry.IsSmoothIntegralModel` (hence `ModelGeometryBoundary.IsFiniteLevelModel` and
  `IsFiniteLevelOfICM`) has **no** quasi-compactness field.  Source 3.2.3 2) asks for finite
  type.  Finite type is therefore **not** part of the corrected finite-level predicate.
* `FiniteLevel.IsSmoothLevelTower` carries `quasiCompact` separately — correct.
* The module docstring of `Conditional/FiniteLevelOfICM` says Mathlib `Smooth` "forces finite
  type" — false.

Fix, batched to the end of the cycle because these are low-level files whose edits rebuild
hundreds of modules: correct the docstring, and add quasi-compactness to the finite-level
predicate (the old single-object predicate does not imply it, so `toIsFiniteLevelOfICM` will need
it as a hypothesis or the production's `productionBaseModel_quasiCompact`).

## Track C — affine extension across the special fibre

Done: `RequestProject/Foundations/CodimOneExtension.lean` (standard axioms only).

* `mem_range_of_forall_minimalPrimes`, `existsUnique_lift_of_forall_minimalPrimes`: if `π` is a
  nonzerodivisor on `A` and `A/πA` is reduced, then a ring map `B → A[1/π]` factors uniquely
  through `A` as soon as it does so at every prime minimal over `πA` (the generic points of the
  special fibre).
* `isReduced_quotient_map_of_smooth`: a smooth algebra over a local ring has reduced special
  fibre.  `existsUnique_lift_of_smooth`: the criterion for smooth algebras over a DVR.

This avoids the Krull intersection `A = ⋂_{ht 1} A_𝔭` (absent from pinned Mathlib): reducedness
of the special fibre makes `πA` radical, so `Ideal.sInf_minimalPrimes` suffices.  It covers the
smooth test class; for all regular test schemes (ramified special fibres) the Krull
intersection, or Serre's criterion, is still needed.

For an affine tower `𝓜 = lim Spec B_i`, the criterion applies to `B = colim B_i` directly.

**Remaining for the modular extension property along this route.**

1. Scheme-level assembly: bridge the repository's `genericFibre` (a pullback) to `A[1/π]` on
   affine charts; glue over non-affine test schemes by uniqueness (separated affine targets).
2. The arithmetic input, stated exactly.  For `Y` smooth over `O = ℤ_(p)` and `η` a generic
   point of the special fibre, `R = 𝒪_{Y,η}` is a DVR of mixed characteristic `(0,p)` whose
   residue field is a function field over `𝔽_p` (in general imperfect), with fraction field `F`.
   Needed: *if `E/F` is an elliptic curve with full level-`N` structure over `F` for every `N`
   prime to `p` (compatibly), then `E` has good reduction over `R`, and every such level
   structure extends over the smooth model.*  This is Néron–Ogg–Šafarevič over an arbitrary DVR
   of mixed characteristic (not only finite extensions of `ℚ_p`), plus extension of the
   marking.  The FLT donor's torsion-specialization theorem (22 modules) is the first candidate
   to benchmark against it.
3. The adjoint passage: the modular carrier is indexed by `PGL₂`; the hypothesis must be a full
   Tate-module trivialization, so the `GL₂ → PGL₂` comparison (or a lifting argument) belongs in
   the proof.
4. Test-class bridge: the smooth class is covered; the healthy-regular class needs the Krull
   intersection form.

Conclusion so far: the purity block need not be charged to the modular pilot in full; its
place is taken by items 1–4, of which 2 is the substantive one.

## Track A — component

Done: `RequestProject/Conditional/Va3ComponentKernelInvariance.lean`.

* `descendedToAmbient_compact_invariant_of_isSeparated`: the compact kernel does not move the
  map `C_p → M_{O_(v₂)}`, proved from separatedness of the ambient model, a DVR target base, and
  smoothness of `C_p` (reduced, flat, dense generic fibre) — no extension property, no
  `hrestrict`.  The old proof used the ambient model's finite-level extension property for
  uniqueness only.
* `compactQuotientToAmbientOfIsSeparated` and `…_eq`: the compact-quotient-to-ambient map built
  this way **is** (by `rfl`) the existing `compactQuotientToAmbient`, so every consumer of that
  map is independent of the false premise: it entered only through a proof argument.

Still open on track A: the stabilizer action on `C_p` (`descendedStabilizerAction`) is built by
extension through `C_p`'s own extension property; for the kernel it should come from lifting
through a relative normalization, which first needs `C_p → M_{O_(v₂)}` exhibited as one.  The
open-and-closed geometry (Remark 3.2.15) still has to be proved at the actual objects.

### Earlier plan for track A

Targets: the exact relative-normalization identification of the descended component; the
compact-kernel action by lifting (`NormalizationLifting.existsUnique_lift_fromNormalization`);
one existing consumer (kernel invariance / compact-quotient assembly) free of finite-level
extension properties.

## Track B — tower (next)

Target: one principal prime-power refinement (`3 → 9`) over the existing level-three model —
frame scheme, forgetting map, finite étaleness, independent surjectivity, generic
interpretation — and a benchmark of the donor's Drinfeld-level producer against it.  Known
Mathlib gap: no group law on an elliptic curve over a base scheme, no `E[N]` as a finite étale
group scheme; division polynomials exist.

## Track B scoping (2026-09-24)

* The integral level-three model is an explicit presentation
  (`StandardModularIntegralLevelThreeAlgebra`: `R[B,C]/(B³-(B+C)³)` localized, universal curve
  `y² + a₁xy + a₃y = x³`); its module docstring states that the universal curve, the level
  sections and the **moduli interpretation over a general base are not re-derived**.  So the
  review's prerequisite A (family-level interpretation) is genuinely open.
* Pinned Mathlib has division polynomials (`EllipticCurve/DivisionPolynomial/Basic`, `Degree`)
  but **no** multiplication formula `x(nP) = φₙ/ψₙ²`, no group law on a Weierstrass curve over a
  base scheme, and no `E[N]` as a finite étale scheme.  The `3 → 9` frame scheme therefore needs
  either that formula (for `n = 3` it can be stated with explicit `φ₃, ψ₃`) or the donor's
  Drinfeld-level material.  Benchmarking the donor is now the first step of track B.

## Track C — Mathlib support for the arithmetic input

`Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean` provides, over the fraction field of an
**arbitrary** DVR: integral models (`exists_isIntegral`), minimal models (`exists_isMinimal`),
reduction, and `IsGoodReduction` (with `isGoodReduction_iff_isElliptic_reduction`).  That is the
right setting for the codimension-one points of test schemes (imperfect residue fields allowed).
Néron–Ogg–Šafarevič itself (unramified Tate module ⇒ good reduction) is not in Mathlib.

## Track B — donor benchmark (2026-09-24)

Donor checked out read-only at `anthropics/fermats-last-theorem` **HEAD `6e837e7`** (not the
snapshot `aa2d8b3` pinned in earlier audits), Lean `v4.33.1`.  Closure sizes are the donor's own
non-Mathlib import closures (method of `docs/FLT_DONOR_PORT_COST_2026-09-22.md`).

| Donor declaration | What it gives | Closure |
|---|---|---|
| `WeierstrassProjModel.exists_relativeGroupLaw_isPointsEval_of_isElliptic_of_invertible_two` | a relative group law on the projective Weierstrass model of an elliptic curve over a Noetherian domain with `2` invertible, agreeing with Mathlib's point group on field points | 72 modules / 21.9k lines |
| `GoodReductionJacobian.RelativeGroupLaw.etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension` | `[n]` is étale for a commutative smooth group law over a local base, `n` invertible | 11 / 1.9k |
| `GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul_of_isUnit` | `[n]` is finite and flat for an abelian-scheme bundle, `n` invertible | 82 / 16.0k |
| union of the three | | **155 / 38.5k** |
| `ModularCurve.FullLevel.exists_levelModuliPackageAbs_isIntegral_adjoin_…_gamma0Pow` (Drinfeld-level producer) | a representing package for the nontrivial Drinfeld-level datum, `q` prime | 395 / 62.4k |

Definitions: `WeierstrassProjModel.RelativeGroupLaw.IsDrinfeldBasisOver` (basis divisor equals
the `q`-torsion ideal) is stated **relative to a group-law structure**; with the first row that
structure exists for elliptic curves.

**Decision for track B.**  Do not port the 395-module producer (prime `q` only, no
prime-power refinements, no forgetting maps).  Port the 155-module core (group law, finite étale
`[n]`), and build the frame schemes here: `E[N] = [N]⁻¹(0)` is finite étale over the base
when `N` is invertible; the full-level-`N` frame scheme is the open-and-closed part of
`E[N] ×_S E[N]` where the pair is a basis; the `9 → 3` forgetting map is `(P,Q) ↦ (3P,3Q)`,
finite étale, and surjective because `[3] : E[9] → E[3]` is.  Correction (2026-09-25, external review): the earlier claim here — that the
level-three coordinate ring over `ℤ_(p)` is a domain only when `-3` is not a square mod `p` —
was **wrong**: it confused a reducible special fibre with a non-domain total ring.  After
inverting `C`, the relation is `3t²+3t+1 = 0` (`t = B/C`), monic up to the unit `3` and
irreducible over `ℚ`, so the ring is flat over `ℤ_(p)` inside a domain.  It is already proved:
`StandardModularLevelThreeIntegrallyClosed` (l. 291) shows the modular coordinate ring is a
domain.  So the donor's group-law theorem (domain base) applies to the whole integral `Y(3)`; no
componentwise workaround.  The backport cost of the 155 modules was measured below.

### Backport trial (measured)

Compiled the donor closure of `etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension`
(10 files, about 1,950 lines) **unchanged** under this project's Lean/Mathlib `v4.28.0`, in
dependency order, outside the repository (`lean --root=<donor>`, scratch output directory):

| File | Result |
|---|---|
| `P2M.Util` (the donor's proof-wrapper elaborator) | compiles |
| `Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier`, `Def_AlgebraicGeometry_RelativeGroupLaw`, `Def_GoodReductionJacobian_RelativeGroupLawKernel` | compile |
| `P2M/Sol/S_…formallyUnramified_schemeNsmul_of_forall_sqZero` (first proof) | fails: `AlgebraicGeometry.FormallyUnramified.of_hom_ext` does not exist in Mathlib 4.28 |

So the definitions and the `P2M` wrapper port as they stand; the cost is in proofs that use
Mathlib lemmas newer than 4.28, each of which must be backported or reproved.  Next step on
track B: supply `FormallyUnramified.of_hom_ext` (or reprove the one use) and continue the trial
to the end of this closure, then to the 155-module core.

## Track B — end-to-end `Y(9) → Y(3)`, step 1 (2026-09-25)

Priority set by the external review of `1f86c93`: one complete artifact (actual scheme,
universal family and marking, finite étale, independent surjectivity, fibrewise modular interpretation)
before any further narrowing.

Done: `RequestProject/Vasiu/StandardModularIntegralUniversalCurve.lean` (standard axioms).
Over the integral coordinate ring `CoordinateRing R`, for **every** base ring `R`:
`universalCurve R` (`y² + a₁xy + a₃y = x³`), `universalCurve_isElliptic`, the two level sections
`(0,0)`, `(C, B+C)` on the curve and on `Ψ₃`, and `map_universalCurve` (base change).

Next: port the donor's relative group law to this family (domain base), `E[9]`, the frame
scheme, `(P,Q) ↦ (3P,3Q)`, finite étaleness, surjectivity, fibrewise modular interpretation.
Roadmap gates closed this iteration so far: **0/17** (unchanged; the production still carries
`hep`, `baseModel_isICM`, `coverModel_isICM`).

## Track B — `Y(9) → Y(3)` end to end (done, 2026-09-25)

The artifact requested by the external review of `1f86c93`, over the integral level-three
model `A = CoordinateRing R` for **every** base ring `R` (in particular `ℤ_(p)`), all with
standard axioms only.

**Method.**  On integral `Y(3)` the smooth factor is `(3c - ω)³`, so `Y(3)` is the `c`-line
minus the four cusps `c = 0, ∞, -ω²/3, ω/3`, and `3`, `ω`, `c`, `e = 3c + ω²`, `f = 3c - ω` are
units.  The trisections of `T = (0,0)` and of `Q₀` are torsors under `E[3] ≅ μ₃²`; PARI/GP
(Lagrange resolvents over `E[3]`, `scripts/level_nine/`) gives them as Kummer extensions by
cube roots of
`(ω-1)c²`, `-9ωc²e²` (for `T`) and `9(ω+2)cf`, `9(ω-1)c` (for `Q₀`) — cusp units, with `∛ω = ζ₉`
appearing as expected — together with explicit coordinates of `P`, `Q` in the Kummer basis.

**Verification.**  The identities (Weierstrass equation, doubling = chord for `3P = T` and
`3Q = Q₀`, invertibility certificates, Galois equivariance) are too large for
`linear_combination` (a first attempt ran out of memory).  They are checked by kernel
evaluation of normal forms over a small verified arithmetic
(`Foundations/KummerNormalForm`: integer polynomials, `ℤ[ω]`, the Kummer basis `uⁱvʲ`, each
with an evaluation homomorphism lemma) and transported to any commutative ring
(`Vasiu/StandardModularLevelNineData`, `…ChecksP`, `…ChecksQ`; 28 identities, about 2 minutes
and ≤ 6 GB per file).

**Results.**

| Requested item | Declaration |
|---|---|
| actual scheme | `LevelNine R = LP ⊗_A LQ` (four cube-root extensions) |
| finite étale | `levelNine_etale`, `levelNine_finite`, `levelNine_free` (via `CubeRootExtension.etale`, standard étale pairs) |
| independent surjectivity | `levelNine_comap_surjective` (faithful flatness, not a moduli argument) |
| universal family and marking | `curveOver`, `markingP_onCurve`, `markingQ_onCurve` (ring-level Weierstrass equations) |
| fibrewise modular interpretation (no comparison with `Sh_{K(9)}`; that bridge is K-CERT) | `fibre_levelNine`: at every field point `3P = T`, `3Q = Q₀`, `P, Q` independent of order 9; `every_lift_realised` + `point_injective`: over an algebraically closed point the level-nine lifts of `(T, Q₀)` are exactly the markings of the points over it |

Supporting: `Foundations/CubeRootExtension` (`A[u]/(u³-κ)` étale, surjective on spectra),
`Vasiu/StandardModularLevelNineFibre` (chord/tangent glue on scaled coordinates, `3P = T`,
equivariance), `Vasiu/StandardModularLevelNineStructure` (the level-three basis exhausts
`E[3]` via the repository's bound `#E[3] ≤ 9`; injectivity; `levelNineLifts_bijective`).

**Not done / honest limits.**

* No functor-of-points representability over arbitrary bases (the family-level moduli gap
  of the review remains, at levels 3 and 9 alike).
* The bijection over non-closed fields (Galois descent of the cube-root data) is not proved;
  over closed fields it is.
* No connection yet to the repository's tower objects (`ModularPrincipalLevelIndex`, the
  prime-to-`p` carrier) or to the adelic action; the level-nine generic fibre is not compared
  with the Shimura double quotient at `K(9)`.
* The method is specific to `3 → 9` (explicit Kummer theory with `μ₃` in the base).  General
  `N → NM` needs either the same computation per level (not scalable) or the donor's group law
  and `E[N]`.  Its value is as a verified test case and as evidence about cost.

**Cost measured.**  About 3,000 Lean lines this iteration (11 new modules), of which the
level-nine artifact is roughly 2,200 plus generated data.  One `3 → 9` edge with explicit
formulas cost about one working session, including building the verification layer.

## Track A — status at cycle end

Unchanged beyond `Va3ComponentKernelInvariance`.  `descendedStabilizerAction` is still built by
`extendGenericAction` from `descendedComponent_extensionProperty`, which descends
`I.sourceComponent_extensionProperty` — itself the finite-level extension property of the
source model (the false premise).  Replacing it needs `C_p → M_{O_(v₂)}` exhibited as a
relative normalization; that identification was not reached.  Remark 3.2.15 geometry and the
wiring of `ofGeometry` into a corrected witness are also open, so the **0 / 17** counter is
unchanged.

## Track 0 — status at cycle end

The false docstring claim ("`Smooth` forces finite type") in `Conditional/FiniteLevelOfICM` is
corrected (comment-only).  Adding quasi-compactness to `IsSmoothIntegralModel` is **deferred**:
it rebuilds hundreds of downstream modules (the 8,000-line transfer file alone takes about 23
minutes) and changes no theorem's truth; it is recorded as an open item.

## Iteration 2 summary and revised estimate

Done: codimension-one extension criterion (track C); kernel invariance without finite-level EP
(track A, one consumer); the complete `Y(9) → Y(3)` artifact (track B); corrections (the
`Y(3)` domain claim, the finite-type docstring).  Not done: any roadmap gate (0 / 17).

Evidence for the estimate: the explicit route produced a full verified tower edge in one
session, but does not generalise; the donor route is still blocked at its first backported
proof.  The review's envelope (15–30 cycles for smooth-class M1) stands; the tower block is
now better understood, not smaller.  Remaining for M1 (smooth class): about **15–28** cycles.
