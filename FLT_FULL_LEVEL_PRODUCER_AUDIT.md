# Technical note: FLT full-level producer audit

Date: 2026-09-15.  Companion to `VA3_FIELDS_H_R_P_WIRING_ROUND_REPORT.md` and to
`docs/FLT_REUSE_LEDGER.md`.

## Question asked

Can the FLT development's arbitrary full-level package machinery — in
particular a producer of the shape
`FullLevel.exists_levelModuliPackageAbs_restrictScalars_gamma0Pow`, together
with the full-level GL2 relabelling laws, the level automorphism multiplication
law, Weil-pairing control, determinant control under relabelling, component
charts and the arithmetic actions/stabilizers — directly instantiate the
finite-level quotient data currently supplied inside
`ActualModularProductionInput` / `StandardModularHeckePrimeToPModel.ModularPrimeToPICM`,
and can it shorten the construction of Va3 6.2.3's field `H`?

## Finding: the donor material is not present in this repository or environment

The repository is standalone by policy (`docs/FLT_REUSE_LEDGER.md`): it contains
**copied source closures only**, under `RequestProject/External/FLT`, with the
licence and provenance in `third_party/fermats-last-theorem`.  The checked-in
upstream snapshot in `third_party/fermats-last-theorem/upstream` consists of

* `Definitions/` — seven regular-local-ring / smooth-algebra definition modules;
* `Theorems/` and `P2M/Sol/` — two theorem wrappers with their proof modules
  (regular stalks of smooth schemes over a discrete valuation ring; regularity
  of a localization at a prime of an étale algebra).

A whole-tree search of the repository *and* of the surrounding filesystem finds
no occurrence of any of

```text
ModularCurve.FullLevel            gl2Laws_of_not_dvd
levelAutBar_mul                   det_eq_of_ker_classify_act_eq_of_relabel_gamma0Pow
exists_forall_weilPairing0_eq_of_eq_map_classify_rigidDataPow
componentChart_integers_eq_of_isCurveOver_of_over_of_comap_levelAutBar_eq
arithmeticGalois_smul_mem_drinfeldRing_iff_of_componentChart
exists_levelModuliPackageAbs_restrictScalars_gamma0Pow
```

and the pinned Mathlib (`v4.28.0`) contains no `FullLevel` modular-curve
namespace, no `levelAutBar`, and no Weil-pairing-level API of this shape.  There
is therefore no dependency cone to mine, no donor closure to build
independently, and no adapter that can be written and checked in this
environment.  The only related FLT candidate that was ever inspected in this
project is recorded in `docs/FLT_REUSE_LEDGER.md` as **R02 framed/theta fine
moduli — DEFERRED**, on the grounds that its closure is thousands of files, it
depends on a newer Mathlib API, and its objects (a framed projective
presentation with a very ample line bundle) are not definitionally this
project's fixed principal-level modular object.

## Consequence for the adapter question

The adapter cannot be *exhibited*, but the interface it would have to hit is
already pinned down by this project, and is worth recording precisely, because
it is short:

1. **Target object.** `StandardModularHeckePrimeToPModel.ModularPrimeToPICM`
   asks, at each compact open `H^p ⊆ G(𝔸_f^p)`, for a finite-level quotient
   `𝓜/H^p` over `ℤ_(p)` (`levels : CompactOpenSubgroup → …`), an identification
   `levelThreeIso` of the level-three member with
   `modularIntegralLevelThreeModel p hp`, and an anti-vacuity witness moving the
   projection at a strictly finer level.
2. **What an arbitrary full-level package must therefore supply.** A functor
   from compact open prime-to-`p` subgroups to schemes over `ℤ_(p)`, with (a)
   the relabelling action of the ambient adelic group, (b) the quotient
   projections for inclusions of levels, (c) an identification of the member at
   full level three with this project's *fixed coordinate presentation*
   `modularIntegralLevelThreeModel`, and (d) a level element acting
   nontrivially on a finer member.  Items (a) and (b) are exactly what a
   full-level relabelling/level-automorphism law would give; items (c) and (d)
   are project-specific and would remain to be proved against the fixed
   coordinate ring of `StandardModularFineLevelThreeScheme` whatever the donor
   provides.
3. **Where a determinant/Weil-pairing law would enter Va3's `H`.** The component
   invariant used by this project's field `H` is the idele class in
   `ℚ^× \ 𝔸_f^× / H^{tor}` (`StandardModularVa3ComponentAction.ToricClassSet`),
   i.e. exactly the determinant/Weil-pairing value of Va3 §3.2.7(3).  The
   corresponding transitivity statement — Va3 Lemma 3.3.2 at the toric target —
   is already a *theorem* here
   (`StandardModularVa3ComponentAction.toricClassAction_transitive`), proved by
   producing the translating idele, which is the toric shadow of "choose a
   relabelling matrix with the required determinant".  A donor determinant law
   would therefore replace a theorem this project already has, not a gap.

## Recommendation

Do not attempt a port of the full-level package on the strength of names alone:
in this environment they denote nothing.  If the donor tree is made available in
a future round, the audit above reduces the integration question to the four
concrete items 2(a)–(d), and the only genuinely new mathematics would be item
2(c), the comparison of the donor's level-three object with this project's fixed
coordinate presentation — which is the same comparison already recorded as the
open item in `docs/FLT_REUSE_LEDGER.md` under R01/R02.
