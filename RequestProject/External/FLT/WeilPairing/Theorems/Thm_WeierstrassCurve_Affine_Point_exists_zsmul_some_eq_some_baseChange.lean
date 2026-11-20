/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_WeierstrassCurve_Affine_Point_exists_zsmul_some_eq_some_baseChange.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.P2M.Sol.S_WeierstrassCurve_Affine_Point_exists_zsmul_some_eq_some_baseChange
import RequestProject.External.FLT.WeilPairing.Compat

universe u v
theorem WeierstrassCurve.Affine.Point.exists_zsmul_some_eq_some_baseChange {R : Type u} [CommRing R] (W : WeierstrassCurve R) (n : ℤ) : ∃ ω : Polynomial (Polynomial R), ∀ {F : Type v} [Field F] [DecidableEq F] [Algebra R F] {x y : F} (h : (W.baseChange F).toAffine.Nonsingular x y), ((W.baseChange F).ψ n).evalEval x y ≠ 0 → ∃ h' : (W.baseChange F).toAffine.Nonsingular (((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x) ((ω.map (Polynomial.mapRingHom (algebraMap R F))).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 3), n • WeierstrassCurve.Affine.Point.some (x := x) (y := y) h = WeierstrassCurve.Affine.Point.some (x := (((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x)) (y := ((ω.map (Polynomial.mapRingHom (algebraMap R F))).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 3)) h' := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_Affine_Point_exists_zsmul_some_eq_some_baseChange.solution
