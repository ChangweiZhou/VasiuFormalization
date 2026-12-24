/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true
namespace P2MW.S_WeierstrassCurve_Affine_CoordinateRing_isPrincipal_prod_XYIdeal_zpow_iff

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors

theorem solution {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F} {ι : Type*} (s : Finset ι) (x y : ι → F) (h : ∀ i, W.toAffine.Nonsingular (x i) (y i)) (m : ι → ℤ) : ((∏ i ∈ s, CoordinateRing.XYIdeal' (h i) ^ m i : (FractionalIdeal W.toAffine.CoordinateRing⁰ W.toAffine.FunctionField)ˣ) : Submodule W.toAffine.CoordinateRing W.toAffine.FunctionField).IsPrincipal ↔ ∑ i ∈ s, m i • Point.some (x := (x i)) (y := (y i)) (h i) = 0 := by
  rw [← ClassGroup.mk_eq_one_iff, ← Point.toClass_eq_zero, map_sum]
  have key : Additive.toMul (∑ i ∈ s, Point.toClass (m i • Point.some (x := (x i)) (y := (y i)) (h i))) =
      ClassGroup.mk (K := W.toAffine.FunctionField) (∏ i ∈ s, CoordinateRing.XYIdeal' (h i) ^ m i) := by
    rw [map_prod, toMul_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zsmul, toMul_zsmul, map_zpow, Point.toClass_some]
    rfl
  rw [← key]
  exact Additive.toMul.apply_eq_iff_eq_symm_apply
