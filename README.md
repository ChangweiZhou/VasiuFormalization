# Vasiu Integral Canonical Model Formalization

Lean 4 (`v4.37.0`) formalization of Vasiu's integral canonical models program for Shimura varieties of abelian type.

## Toolchain & Isolated Dependencies

- **Lean**: `leanprover/lean4:v4.37.0`
- **Mathlib**: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (`v4.37.0`)
- **AxiomMath/Stacks**: `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e` — strictly isolated to `RequestProject/Bridge/Stacks*.lean` and `RequestProject/Bridge/AxiomGateStacks.lean` (see [docs/STACKS_DEPENDENCY.md](docs/STACKS_DEPENDENCY.md))
- **TauCeti**: `8da081f38942c3b2b4930ac863f772106d6ef9d8` (`v4.37.0`) — strictly isolated to `RequestProject/Bridge/TauCeti*.lean` and `RequestProject/Bridge/AxiomGate.lean` (see [docs/TAUCETI_DEPENDENCY.md](docs/TAUCETI_DEPENDENCY.md))
- **PaperLib (`google-deepmind/formal-papers`)**: `a83cc06f548cf3e81555fba2de928e8d66fbe8e5` — strictly isolated to `RequestProject/Bridge/PaperLib*.lean` and `#print axioms`-verified standard-only

## Architecture & Roadmap Milestones (M1–M4)

See [docs/VASIU_ROADMAP_20261230.md](docs/VASIU_ROADMAP_20261230.md) and [docs/CM_MAIN_THEOREM_PLAN.md](docs/CM_MAIN_THEOREM_PLAN.md) for the complete formalization architecture:

- **Milestone M1 (Unconditional CM Main Theorem & $\mathrm{GL}_2$ Modular Canonical Model)**:
  - `RequestProject/Vasiu/CMMainTheorem.lean` (`VasiuICM.CanonicalShimuraModel.cmMainTheorem`)
  - `RequestProject/Vasiu/ModularCanonicalModelComplete.lean` (`VasiuICM.StandardModularPeriodUniformization.stage_isCanonicalModel`)
- **Milestone M2 ($\mathrm{GSp}_{2g}$ Shimura Datum & Siegel Prime-to-$p$ Moduli Tower)**:
  - `RequestProject/Vasiu/GSpShimuraDatum.lean`
  - `RequestProject/Vasiu/SiegelModuliTower.lean`
- **Milestone M3 (Finite Flat Group Scheme Truncations & Stacks Bridge)**:
  - `RequestProject/Bridge/StacksFiniteFlat.lean`
  - `RequestProject/Vasiu/FiniteFlatGroupTruncation.lean`
- **Milestone M4 (Healthy Smooth Extension, Derived Central Isogeny Transfer & Unified Abelian-Type ICM)**:
  - `RequestProject/Va3/DerivedCentralIsogeny.lean`, `RequestProject/Va3/Remark3214.lean`, `RequestProject/Va3/SHSCentralIsogenyTransfer.lean`
  - `RequestProject/Vasiu/HealthySmoothExtension.lean`
  - `RequestProject/Vasiu/AbelianTypeICMComplete.lean` (`VasiuICM.AbelianTypeICMComplete.abelianTypeICM_unified_complete`)

All `7,962` modules in `RequestProject/` compile with `0` `sorry`, `0` custom axioms, and standard-only `#print axioms` (`<= {propext, Classical.choice, Quot.sound}`).
