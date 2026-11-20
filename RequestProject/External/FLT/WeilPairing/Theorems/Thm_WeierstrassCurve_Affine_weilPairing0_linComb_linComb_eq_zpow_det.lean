/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_WeierstrassCurve_Affine_weilPairing0_linComb_linComb_eq_zpow_det.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.P2M.Sol.S_WeierstrassCurve_Affine_weilPairing0_linComb_linComb_eq_zpow_det
import RequestProject.External.FLT.WeilPairing.Compat

set_option autoImplicit false

open WeierstrassCurve IsDedekindDomain WithZero open WeierstrassCurve.Affine hiding weilPairing0_add_left weilPairing0_self

theorem WeierstrassCurve.Affine.weilPairing0_linComb_linComb_eq_zpow_det
    {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]
    (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing]
    {n : ℕ} (hn : (n : K) ≠ 0) (S T : (W⁄K).Point) (hS : (n : ℤ) • S = 0) (hT : (n : ℤ) • T = 0)
    (g : Matrix (Fin 2) (Fin 2) ℤ) :
    weilPairing0 W K n (g 0 0 • S + g 1 0 • T) (g 0 1 • S + g 1 1 • T) =
      weilPairing0 W K n S T ^ g.det := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_Affine_weilPairing0_linComb_linComb_eq_zpow_det.solution
