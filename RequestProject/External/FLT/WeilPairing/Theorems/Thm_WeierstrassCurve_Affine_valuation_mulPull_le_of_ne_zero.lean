/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_WeierstrassCurve_Affine_valuation_mulPull_le_of_ne_zero.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_FunctionFieldPullback
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.P2M.Sol.S_WeierstrassCurve_Affine_valuation_mulPull_le_of_ne_zero
import RequestProject.External.FLT.WeilPairing.Compat

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
theorem WeierstrassCurve.Affine.valuation_mulPull_le_of_ne_zero {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing] {n : ℕ} (hn : (n : K) ≠ 0) (P : (W⁄K).Point) (hP : P ≠ 0) (hnP : (n : ℤ) • P ≠ 0) (h : (W⁄K).FunctionField) (k : ℕ) (hh : (placeOf W K ((n : ℤ) • P) hnP).valuation (W⁄K).FunctionField h ≤ exp (-(k : ℤ))) : (placeOf W K P hP).valuation (W⁄K).FunctionField (mulPull W K n h) ≤ exp (-(k : ℤ)) := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_Affine_valuation_mulPull_le_of_ne_zero.solution
