# Lean 4.37.0 migration and TauCeti bridge (roadmap step 0), December 2026

Branch `step0/lean-4.37-tauceti`, merged into `main` once the whole project builds.

## Pins
- Lean `v4.37.0`; Mathlib `b19a33db` (the commit TauCeti v4.37.0 and formal-papers pin);
  AxiomMath/Stacks `d759079e`; TauCeti `8da081f3` (tag v4.37.0).
- TauCeti is imported only by `RequestProject/Bridge/TauCeti*.lean`, Stacks only by
  `RequestProject/Bridge/Stacks.lean`.

## What changed in existing files
- About 110 files needed Lean/Mathlib API updates. No theorem statement was changed. The recurring
  patterns: `Ideal.map`/`Ideal.comap`/`RingHom.ker` now take ring homomorphisms (wrap algebra maps
  and equivalences with `RingHomClass.toRingHom`), renamed lemmas (`Pi.ringHom` → `RingHom.pi`,
  `AlgHom.coe_ringHom_injective` → `AlgHom.toRingHom_injective`, `linearProjOfIsCompl` →
  `projectionOnto`, …), `backward.isDefEq.respectTransparency false` where instance diamonds
  appeared, and a few `erw`/`rfl` repairs.
- Name clashes with TauCeti: the repository's copies of declarations ported from the Anthropic FLT
  project that TauCeti also defines were renamed, content unchanged:
  `PeriodPair.weierstrassCurve*` → `PeriodPair.weierstrassCurveFLT*`,
  `PeriodPair.equation_weierstrassP` → `PeriodPair.equation_weierstrassP_FLT`,
  `WeierstrassCurve.cusp` (over `ℤ`) → `WeierstrassCurve.intCusp`.
- `External/FLT/SmoothRegular/PolynomialAscent.lean`: Mathlib now proves polynomial ascent of
  regularity (`Polynomial.isRegularRing_of_isRegularRing`). The two results of the port used
  elsewhere keep their statements and follow from it; two internal fibre lemmas, unused outside
  the file and timing out on the new pins, were dropped.

## New bridge files (all `#print axioms`: propext, Classical.choice, Quot.sound)
- `Bridge/TauCeti.lean`, `Bridge/TauCetiLevelThree*.lean`: level-three moduli comparison.
- `Bridge/TauCetiArtin.lean`: `finiteArtinMap`, the geometric global Artin map of `(𝔸_f ⊗ E)ˣ`.
- `Bridge/TauCetiLatticeClassification.lean`: CM-5a, `exists_scale_of_map_j_eq`.
- `Bridge/TauCetiCMLattice.lean`: CM-4a/4b, `isIntegral_j_latticePair`,
  `exists_numberField_model_latticePair`.
- `Bridge/TauCetiTorsionAlgebraic.lean`: CM-4c, `isIntegral_weierstrassP_of_torsion`.
- `Bridge/TauCetiGoodReduction.lean`: CM-4d, `finite_not_exists_hasGoodReduction`.

## Status of roadmap step 4 (M1)
`stage_isCanonicalModel_of_cmMainTheorem` compiles on these pins with the real Artin map and only
the standard axioms: the generic fibre is the canonical model given `CMMainTheorem` (Shimura 5.4
with level). The plan for `CMMainTheorem` and its progress are in the project notes
(`CM_MAIN_THEOREM_PLAN.md`): groups 1, 2, 4a–4d and 5a are proved.
