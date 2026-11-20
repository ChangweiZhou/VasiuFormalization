/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import Mathlib
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.P2M.Sol.S_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed
import RequestProject.External.FLT.WeilPairing.Compat

theorem WeierstrassCurve.Affine.Point.exists_zsmul_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K] (E : WeierstrassCurve K) [E.IsElliptic] {n : ℤ} (hn : n ≠ 0) (P : E.toAffine.Point) : ∃ Q : E.toAffine.Point, n • Q = P := by p2m_exact_reverting @_root_.P2MW.S_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed.solution
