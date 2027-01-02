# Vasiu Integral Canonical Models Formalization Roadmap (Post-Audit Completion, 2026-12-30)

Repository: `ChangweiZhou/VasiuFormalization`
Active development branch: `gemini/roadmap-20261230`
Toolchain & manifest pins:
- Lean: `leanprover/lean4:v4.37.0`
- `mathlib`: `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
- `TauCeti`: `8da081f38942c3b2b4930ac863f772106d6ef9d8`
- `PaperLib`: `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`
- `Stacks`: `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`

## 1. Milestone M1 (`GL₂`, `p ≥ 5`) — COMPLETED UNCONDITIONALLY

**Step 4 (`CMMainTheorem` & Unconditional M1 Closure) — DONE (2026-12-30):**
- `RequestProject/Bridge/CMQuadraticPowerBasis.lean`: monogenic `ℤ`-power basis `pb` of `𝓞 E` (`pb.dim = 2`, `b ≠ 0`, `b ^ 2 - 4 * c < 0`) for any imaginary quadratic field `E`.
- `RequestProject/Bridge/CMFrobeniusPlace.lean`: Chebotarev Frobenius exposing `w | v | p` with `v.asIdeal = (p, pb.gen - r)`, uniformizer valuation dictionary, and ray-class idele decomposition `s * π_v = k * u` at modulus `(N₁)`.
- `RequestProject/Vasiu/CMIdealLattice.lean` & `RequestProject/Vasiu/CMReciprocityAlgebra.lean`: decoupled CM ideal-lattice core (`exists_int_of_hodgeVec_mem_lattice`, `mem_hodgePair_lattice_iff`).
- `RequestProject/Vasiu/CMPrincipalLattice.lean`: semilocal integral adele dictionary (`adelicOrbit_principal_mem_integral_iff`), Galois field `F ⊆ ℂ` over `ℚ` inside `j(Ē)`, levelwise matching of lattices and `IsLatticeRep`, and `LevelConstant.exists_forall_level` for the principal `𝓞 E`-lattice `G₀` and its positive integer scalar multiples `G₁ = f • G₀`.
- `RequestProject/Vasiu/CMMainTheorem.lean`: quotient-isogeny descent from `G₁ = G * M` (`M ∈ GL₂(𝔸_f) ∩ M₂(Ẑ)`) to arbitrary `G ∈ GL₂(𝔸_f)` (arbitrary orders), proving `VasiuICM.CanonicalShimuraModel.cmMainTheorem` unconditionally.
- `RequestProject/Vasiu/ModularCanonicalModelComplete.lean`: proves `stage_isCanonicalModel` unconditionally alongside `modular_targetMSpine_independentGeneric`, verified via `#print axioms` to depend only on `[propext, Classical.choice, Quot.sound]`.

## 2. Steps 5–10 (Milestones M2–M4 Spine & Post-Audit Modules) — COMPLETED

1. **Step 5 (Bridge Axiom Gates, Decoupled Central Isogeny & `GSp_{2g}` Shimura Datum)**:
   - `RequestProject/Bridge/AxiomGate.lean` & `RequestProject/Bridge/AxiomGateStacks.lean`: centralized `#print axioms` audit gates across all 31 `RequestProject/Bridge/*` modules (`27` `TauCeti`/`PaperLib`-side + `4` `Stacks`/Mathlib-side, including anti-leakage verification on `PaperLib`-backed `CMConjugateLattice.lean`).
   - `RequestProject/Va3/DerivedCentralIsogeny.lean` & `RequestProject/Va3/Remark3214.lean`: decouples `DerivedCentralIsogenyData` (`G₁^der → G₂^der`) from `Remark3214.lean`.
   - `RequestProject/Vasiu/GSpShimuraDatum.lean`: standard `2g × 2g` symplectic matrix `J_g`, `GSp(2g, R)` similitude multiplier `ν` with `ker ν = Sp(2g, R)`, `SiegelHodgeDomain g` with `GSp(2g, ℝ)^+` conjugation action, isotropic/complementary Hodge filtration `V_ℂ = F⁰ ⊕ F̄⁰`, and `g = 1` specialization to `GL₂` / `ModularCurveShimura.HodgeDomain`.

2. **Step 6 (Siegel Moduli Tower Spine — Milestone M2)**:
   - `RequestProject/Vasiu/SiegelModuliTower.lean`: prime-to-`p` level index system `SiegelLevelIndex p` (`N ≥ 3`, `(N, p) = 1`), away-from-`p` principal congruence subgroups `K_g^p(N) ≤ GSp(2g, 𝔸_f^p)` and integral `K_g(N) ≤ GSp(2g, ℤ)`, antitonicity, `GSp(2g, ℤ̂^p)` Hecke compatibility, and `g = 1` specialization.

3. **Step 7 (Finite Flat Group Schemes & `[p^n]`-Truncation Systems)**:
   - `RequestProject/Bridge/StacksFiniteFlat.lean`: isolated `StacksFrontier` bridge for finite locally free morphisms (Tag `02KA` / `01C6`) and faithfully flat section injectivity (Tag `02VW`, SGA 3 VIB 12.3).
   - `RequestProject/Vasiu/FiniteFlatGroupTruncation.lean`: finite flat and finite locally free `AffineGroupHopf` schemes, base-change stability, and `[p^n]`-truncation inductive systems (`TruncationSystem`, `bt1`).

4. **Step 8 (Standard Hodge Situation Tensors & `OPEN-5` `Va3 6.2.3` `G₁ ⇒ G₂` Transfer)**:
   - `RequestProject/Va3/SHSCentralIsogenyTransfer.lean`: `SHSHodgeDeRhamPackage`, `SHSCentralIsogenyContext` consuming `DerivedCentralIsogenyData`, and `existsICM_G2_of_SHSCentralIsogeny`.

5. **Step 9 (Healthy & Smooth Regular Test-Scheme Extension — Routes 9A / 9B)**:
   - `RequestProject/Vasiu/HealthySmoothExtension.lean`: unconditional `normalFlatGenericClopenExtension_smoothTestClass_unconditional` (Stacks `056S` + flat generic-fibre density), clean `DeJongCrystallineDieudonneExtension` (Route 9A) and `ToroidalBoundaryControl` (Route 9B) interfaces with **zero** reliance on `[Fa4]` or `[Mo, 3.6]`, unconditional `gl2_smooth_extension_unconditional` (`p ≥ 5`), and `shs_pullback_extension_of_transfer`.

6. **Step 10 (Unified `10A` Siegel/PEL + `10B` Abelian-Type ICM Theorem)**:
   - `RequestProject/Vasiu/AbelianTypeICMComplete.lean`: `UnifiedAbelianTypeICMInput`, `abelianTypeICM_unified_complete` unifying `targetMSpine_sourceFaithful` (`10A`) with `gst_8_2_4_preabelian_transfer_sourceFaithful_of_geometry` (`10B`), and `milestoneM1_GL2_unconditional` (`GL₂`, `p ≥ 5`).

## 3. Step-by-Step Checklist

- [x] **Step 4 (Milestone M1)**: Unconditional `CMMainTheorem` + `stage_isCanonicalModel` + `modular_targetMSpine_independentGeneric` (`0` `sorry`, standard axioms).
- [x] **Step 5**: `Bridge/AxiomGate.lean` + `Bridge/AxiomGateStacks.lean` + `Va3/DerivedCentralIsogeny.lean` + `Vasiu/GSpShimuraDatum.lean` (`0` `sorry`, standard axioms).
- [x] **Step 6**: `Vasiu/SiegelModuliTower.lean` (`0` `sorry`, standard axioms).
- [x] **Step 7**: `Bridge/StacksFiniteFlat.lean` + `Vasiu/FiniteFlatGroupTruncation.lean` (`0` `sorry`, standard axioms).
- [x] **Step 8**: `Va3/SHSCentralIsogenyTransfer.lean` (`OPEN-5`, `0` `sorry`, standard axioms).
- [x] **Step 9**: `Vasiu/HealthySmoothExtension.lean` (Routes 9A/9B, zero `[Fa4]`/`[Mo, 3.6]`, `0` `sorry`, standard axioms).
- [x] **Step 10 (`10A + 10B`)**: `Vasiu/AbelianTypeICMComplete.lean` (`0` `sorry`, standard axioms).

## Final Verification & Full-Repository Build Summary (2027-01-02)

- **Toolchain**: `leanprover/lean4:v4.37.0` (`Mathlib` `b19a33d`, `AxiomMath/Stacks` `d759079`, `TauCeti` `8da081f`, `PaperLib` `a83cc06`).
- **Full-Repository Compilation**: **`7,962 / 7,962`** active `RequestProject` modules compiled cleanly (`rc = 0`, `7,962` verified `.olean` binaries).
- **Proof Hygiene & Bridge Isolation**:
  - `0` `sorry`, `0` `admit`, `0` custom `axiom` declarations, and `0` `unsafe` declarations across all Milestone M1–M4 modules.
  - `100%` Bridge isolation across all `7,962` modules (`TauCeti.*`, `PaperLib.*`, and `Stacks*.*` imports strictly confined to `RequestProject/Bridge/`).
  - **`108 / 108`** audited theorem declarations (`60` Phase A + `48` Phase B) verified via official `#print axioms` to depend strictly on Lean's standard axioms (`<= {propext, Classical.choice, Quot.sound}`).
- **Repository Hygiene Cleanup**: Permanently retired the `68` deprecated October-2026 historical caller modules and removed `1,019` obsolete historical round reports, iteration logs, and uncompiled scratch donor files (`1,087` obsolete files purged in total).
- **Milestone Commits (`gemini/roadmap-20261230`)**:
  - Roadmap baseline commit: `bee04c82d6e4247ed4260b465b52d94290f75da3`
  - Stage 1 (Milestone M1 — Unconditional CM Main Theorem & $\mathrm{GL}_2$ Modular Canonical Model): `d9227ecaced8e99edfe1598079f8e669662d7735`
