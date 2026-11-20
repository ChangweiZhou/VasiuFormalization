/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_exists_map_weilFun_eq_mul_weilFun_smul.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib.Tactic.Ring
import RequestProject.External.FLT.WeilPairing.Definitions.Def_FLTPrelim_GaloisRep
import RequestProject.External.FLT.WeilPairing.Definitions.Def_EllipticCurve_WeilPairingFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_placeOf_smul_of_algEquiv
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_valuation_weilFun
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_weilFun_ne_zero
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_FunctionField_exists_eq_algebraMap_of_valuation_eq_one
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_exists_map_weilFun_eq_mul_weilFun_smul

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open Polynomial
open scoped Polynomial.Bivariate

namespace WeilGal

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic]

theorem smul_point_ne_zero (σ : K ≃ₐ[F] K) {P : (W⁄K).Point} (hP : P ≠ 0) : σ • P ≠ 0 := by
  intro h
  apply hP
  have : σ • (0 : (W⁄K).Point) = 0 := smul_zero σ
  rw [← this] at h
  exact Point.map_injective _ (by rw [Point.algEquiv_smul_def, Point.algEquiv_smul_def] at h; exact h)

theorem smul_point_eq_iff (σ : K ≃ₐ[F] K) {P Q : (W⁄K).Point} : σ • P = σ • Q ↔ P = Q :=
  ⟨fun h => Point.map_injective _
    (by rw [Point.algEquiv_smul_def, Point.algEquiv_smul_def] at h; exact h), fun h => by rw [h]⟩

omit [DecidableEq K] in
theorem exists_eq_algebraMap [DecidableEq K] [IsDedekindDomain (W⁄K).CoordinateRing]
    {f : (W⁄K).FunctionField}
    (hf : ∀ (P : (W⁄K).Point) (hP : P ≠ 0), (placeOf W K P hP).valuation (W⁄K).FunctionField f = 1) :
    ∃ c : K, c ≠ 0 ∧ f = algebraMap K (W⁄K).FunctionField c := by
  apply WeierstrassCurve.Affine.FunctionField.exists_eq_algebraMap_of_valuation_eq_one (W := W⁄K)
  intro v
  obtain ⟨P, hP, rfl⟩ := placeOf_surjective W K v
  exact hf P hP

end WeilGal

theorem solution {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] [IsDedekindDomain (W⁄K).CoordinateRing] {n : ℕ} (hn : (n : K) ≠ 0) (σ : K ≃ₐ[F] K) (Φ : (W⁄K).FunctionField →+* (W⁄K).FunctionField) (hΦ : ∀ p : K[X][Y], Φ (algebraMap (W⁄K).CoordinateRing (W⁄K).FunctionField (CoordinateRing.mk (W⁄K) p)) = algebraMap (W⁄K).CoordinateRing (W⁄K).FunctionField (CoordinateRing.mk (W⁄K) (p.map (mapRingHom (σ : K →+* K))))) {T : (W⁄K).Point} (hT : (n : ℤ) • T = 0) : ∃ c : Kˣ, Φ (weilFun W K n T) = algebraMap K (W⁄K).FunctionField (c : K) * weilFun W K n (σ • T) := by
  have hσT : (n : ℤ) • (σ • T) = 0 := by rw [← Point.algEquiv_smul_zsmul, hT, smul_zero]
  have hg0 := WeierstrassCurve.Affine.weilFun_ne_zero W hn hσT
  suffices h : ∃ c : K, c ≠ 0 ∧ Φ (weilFun W K n T) / weilFun W K n (σ • T) = algebraMap K _ c by
    obtain ⟨c, hc0, hc⟩ := h
    exact ⟨Units.mk0 c hc0, by rw [Units.val_mk0, ← hc, div_mul_cancel₀ _ hg0]⟩
  apply WeilGal.exists_eq_algebraMap W
  intro Q hQ

  set P := σ⁻¹ • Q with hPdef
  have hP : P ≠ 0 := WeilGal.smul_point_ne_zero W σ⁻¹ hQ
  have hQP : σ • P = Q := smul_inv_smul σ Q
  have hσP : σ • P ≠ 0 := by rw [hQP]; exact hQ
  have hplace : placeOf W K Q hQ = placeOf W K (σ • P) hσP := by
    congr 1; exact hQP.symm
  rw [map_div₀, hplace, WeierstrassCurve.Affine.valuation_placeOf_smul_of_algEquiv W σ Φ hΦ hP hσP,
    WeierstrassCurve.Affine.valuation_weilFun W hn hT P hP,
    WeierstrassCurve.Affine.valuation_weilFun W hn hσT (σ • P) hσP]
  have e1 : ((n : ℤ) • (σ • P) = σ • T) = ((n : ℤ) • P = T) := by
    rw [← Point.algEquiv_smul_zsmul, WeilGal.smul_point_eq_iff]
  have e2 : ((n : ℤ) • (σ • P) = 0) = ((n : ℤ) • P = 0) := by
    rw [← Point.algEquiv_smul_zsmul]
    conv_lhs => rw [← smul_zero σ]
    rw [WeilGal.smul_point_eq_iff]
  simp only [e1, e2]
  have hne : ∀ c : Prop, ∀ [Decidable c], (if c then (exp (-1 : ℤ) : ℤᵐ⁰) else 1) ≠ 0 := by
    intro c _; split_ifs; exacts [WithZero.coe_ne_zero, one_ne_zero]
  exact div_self (div_ne_zero (hne _) (hne _))
