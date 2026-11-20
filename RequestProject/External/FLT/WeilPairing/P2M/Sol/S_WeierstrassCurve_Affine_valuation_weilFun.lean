/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_valuation_weilFun.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_weilNum
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_valuation_weilFun

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors

theorem solution {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing] {n : ℕ} (hn : (n : K) ≠ 0) {T : (W⁄K).Point} (hT : (n : ℤ) • T = 0) (P : (W⁄K).Point) (hP : P ≠ 0) : (placeOf W K P hP).valuation (W⁄K).FunctionField (weilFun W K n T) = (if (n : ℤ) • P = T then exp (-1 : ℤ) else 1) / (if (n : ℤ) • P = 0 then exp (-1 : ℤ) else 1) := by
  rw [weilFun, map_div₀, WeierstrassCurve.Affine.valuation_weilNum W hn hT P hP,
    WeierstrassCurve.Affine.valuation_weilNum W hn (smul_zero _) P hP]
