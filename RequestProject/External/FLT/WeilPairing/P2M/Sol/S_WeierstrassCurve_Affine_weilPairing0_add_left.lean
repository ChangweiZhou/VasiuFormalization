/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_weilPairing0_add_left.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_exists_transEquiv_weilFun_eq
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_weilFun_ne_zero
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true
namespace P2MW.S_WeierstrassCurve_Affine_weilPairing0_add_left

p2m_open "WeierstrassCurve P2MW.S_WeierstrassCurve_Affine_weilPairing0_add_left.WeierstrassCurve WeierstrassCurve.Affine P2MW.S_WeierstrassCurve_Affine_weilPairing0_add_left.WeierstrassCurve.Affine IsDedekindDomain WithZero"

namespace WeierstrassCurve
p2m_export "WeierstrassCurve" "Affine"
namespace Affine
p2m_export "WeierstrassCurve.Affine" "CoordinateRing FunctionField Point weilFun weilPairing0 transEquiv_weilFun transEquiv transEquiv_add exists_transEquiv_weilFun_eq weilFun_ne_zero"
namespace LawAddL
p2m_open "WeierstrassCurve.Affine WeierstrassCurve"

variable {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing]

theorem weilPairing0_eq {n : ℕ} (hn : (n : K) ≠ 0) {S T : (W⁄K).Point} (hT : (n : ℤ) • T = 0) {c : Kˣ}
    (h : transEquiv W K S (weilFun W K n T) = algebraMap K (W⁄K).FunctionField (c : K) * weilFun W K n T) :
    weilPairing0 W K n S T = c := by
  have h' := transEquiv_weilFun W K ⟨c, h⟩
  rw [h] at h'
  have := mul_right_cancel₀ (weilFun_ne_zero W hn hT) h'
  exact Units.ext ((algebraMap K (W⁄K).FunctionField).injective this).symm

end WeierstrassCurve.Affine.LawAddL

open WeierstrassCurve.Affine.LawAddL in
theorem solution {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing] {n : ℕ} (hn : (n : K) ≠ 0) (S S' T : (W⁄K).Point) (hS : (n : ℤ) • S = 0) (hS' : (n : ℤ) • S' = 0) (hT : (n : ℤ) • T = 0) : weilPairing0 W K n (S + S') T = weilPairing0 W K n S T * weilPairing0 W K n S' T := by
  have h1 := transEquiv_weilFun W K (exists_transEquiv_weilFun_eq W hn S T hS hT)
  have h2 := transEquiv_weilFun W K (exists_transEquiv_weilFun_eq W hn S' T hS' hT)
  apply weilPairing0_eq W hn hT
  rw [transEquiv_add, AlgEquiv.trans_apply, h2, map_mul, AlgEquiv.commutes, h1, Units.val_mul, map_mul]
  ring
