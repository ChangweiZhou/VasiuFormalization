/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_exists_transEquiv_weilFun_eq.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_transEquiv_weilFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_weilFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_weilFun_ne_zero
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_exists_transEquiv_weilFun_eq

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero

theorem solution {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing] {n : ℕ} (hn : (n : K) ≠ 0) (S T : (W⁄K).Point) (hS : (n : ℤ) • S = 0) (hT : (n : ℤ) • T = 0) : ∃ c : Kˣ, transEquiv W K S (weilFun W K n T) = algebraMap K (W⁄K).FunctionField (c : K) * weilFun W K n T := by
  have hg0 := weilFun_ne_zero W hn hT
  have hval : ∀ v : HeightOneSpectrum (W⁄K).CoordinateRing,
      v.valuation (W⁄K).FunctionField (transEquiv W K S (weilFun W K n T) / weilFun W K n T) = 1 := by
    intro v
    obtain ⟨P, hP, rfl⟩ := placeOf_surjective W K v
    rw [map_div₀, valuation_transEquiv_weilFun W hn S hT P hP, valuation_weilFun W hn hT P hP, smul_add, hS,
      add_zero, div_self]
    refine div_ne_zero ?_ ?_ <;> split_ifs <;> simp
  obtain ⟨c, hc0, hc⟩ :=
    WeierstrassCurve.Affine.FunctionField.exists_eq_algebraMap_of_valuation_eq_one (W := W.baseChange K) hval
  exact ⟨Units.mk0 c hc0, by rw [Units.val_mk0, ← hc, div_mul_cancel₀ _ hg0]⟩
