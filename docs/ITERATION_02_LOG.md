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
