/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_ncard_fibSet.lean`, under Apache-2.0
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
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_fibSet_finite
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_ncard_fibSet

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped nonZeroDivisors

namespace WeilDiv

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic]

theorem torsion_finite {n : ℕ} (hn : (n : K) ≠ 0) :
    {S : (W⁄K).Point | (n : ℤ) • S = 0}.Finite := by
  have hcard := WeierstrassCurve.card_torsion_of_isAlgClosed (K := K) W hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  haveI : Finite (Submodule.torsionBy ℤ (W⁄K).Point n) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hn0)
  have hset : {S : (W⁄K).Point | (n : ℤ) • S = 0} =
      ((Submodule.torsionBy ℤ (W⁄K).Point n : Submodule ℤ (W⁄K).Point) : Set (W⁄K).Point) := by
    ext S
    rw [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_torsionBy_iff]
  rw [hset]
  exact Set.toFinite _

theorem card_torsion_toFinset {n : ℕ} (hn : (n : K) ≠ 0) :
    (torsion_finite W hn).toFinset.card = n ^ 2 := by
  rw [← WeierstrassCurve.card_torsion_of_isAlgClosed (K := K) W hn, ← Nat.card_eq_card_finite_toFinset]
  have hset : {S : (W⁄K).Point | (n : ℤ) • S = 0} =
      ((Submodule.torsionBy ℤ (W⁄K).Point n : Submodule ℤ (W⁄K).Point) : Set (W⁄K).Point) := by
    ext S
    rw [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_torsionBy_iff]
  rw [hset]
  rfl

theorem card_fibSet_toFinset {n : ℕ} (hn : (n : K) ≠ 0) (Q : (W⁄K).Point) :
    (WeierstrassCurve.Affine.fibSet_finite W hn Q).toFinset.card = n ^ 2 := by
  classical
  haveI : (W⁄K).IsElliptic := by
    dsimp only [Affine.baseChange, WeierstrassCurve.baseChange]; infer_instance
  have hn0 : (n : ℤ) ≠ 0 := by
    have : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
    exact_mod_cast this
  obtain ⟨P₀, hP₀⟩ := WeierstrassCurve.Affine.Point.exists_zsmul_eq_of_isAlgClosed (W⁄K) hn0 Q
  set s := (WeierstrassCurve.Affine.fibSet_finite W hn Q).toFinset with hs
  set t := (torsion_finite W hn).toFinset with ht
  have hts : s = t.image (· + P₀) := by
    ext P
    simp only [hs, ht, Set.Finite.mem_toFinset, mem_fibSet, Finset.mem_image, Set.mem_setOf_eq]
    constructor
    · intro hP
      exact ⟨P - P₀, by rw [smul_sub, hP, hP₀, sub_self], sub_add_cancel P P₀⟩
    · rintro ⟨S, hS, rfl⟩
      rw [smul_add, hS, hP₀, zero_add]
  rw [hts, Finset.card_image_of_injective _ (add_left_injective P₀), card_torsion_toFinset W hn]

end WeilDiv

theorem solution {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) (Q : (W⁄K).Point) : (fibSet W K n Q).ncard = n ^ 2 := by
  rw [Set.ncard_eq_toFinset_card _ (WeierstrassCurve.Affine.fibSet_finite W hn Q)]
  exact WeilDiv.card_fibSet_toFinset W hn Q
