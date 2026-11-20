/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_eq_zero_of_forall_weilPairing0_eq_one.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_eq_zero_of_forall_transEquiv_eq
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_mulPull_le_of_ne_zero
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_weilFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_exists_transEquiv_weilFun_eq
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_eq_zero_of_forall_weilPairing0_eq_one

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero

theorem solution {F K : Type*} [Field F] [Field K] [Algebra F K]
    [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing]
    {n : ℕ} (hn : (n : K) ≠ 0) (T : (W⁄K).Point) (hT : (n : ℤ) • T = 0)
    (h : ∀ S : (W⁄K).Point, (n : ℤ) • S = 0 → weilPairing0 W K n S T = 1) : T = 0 := by
  refine WeierstrassCurve.Affine.eq_zero_of_forall_transEquiv_eq W hn
    (fun P hP hnP h' k hh => WeierstrassCurve.Affine.valuation_mulPull_le_of_ne_zero W hn P hP hnP h' k hh)
    (weilFun W K n T) ?_ ?_
  · intro P hP hnP
    rw [WeierstrassCurve.Affine.valuation_weilFun W hn hT P hP, if_neg hnP, div_one]
  · intro S hS
    have hc := WeierstrassCurve.Affine.exists_transEquiv_weilFun_eq W hn S T hS hT
    rw [WeierstrassCurve.Affine.transEquiv_weilFun W K hc, h S hS, Units.val_one, map_one, one_mul]
