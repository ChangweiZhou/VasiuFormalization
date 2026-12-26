/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, files
`Theorems/Thm_PeriodPair_exists_variableChange_smul_weierstrassCurveFLT_eq.lean` and
`P2M/Sol/S_PeriodPair_exists_variableChange_smul_weierstrassCurveFLT_eq.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the wrapper and its 17-line proof module are merged into one file (the proof is
the donor's, verbatim); imports are rooted inside this standalone repository.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import RequestProject.External.FLT.LatticeUniformization.Theorems.Thm_PeriodPair_jLattice_surjective

set_option autoImplicit false

/-- **Every elliptic curve over `ℂ` comes from a lattice**: it is a Weierstrass variable change
of the curve `y² = 4x³ - g₂x - g₃` (in the normalization of `PeriodPair.weierstrassCurveFLT`)
attached to some complex period lattice. -/
theorem PeriodPair.exists_variableChange_smul_weierstrassCurveFLT_eq (E : WeierstrassCurve ℂ)
    [E.IsElliptic] :
    ∃ (L : PeriodPair) (C : WeierstrassCurve.VariableChange ℂ), C • L.weierstrassCurveFLT = E := by
  obtain ⟨L, hΔ, hj⟩ := PeriodPair.jLattice_surjective E.j
  haveI : L.weierstrassCurveFLT.IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr hΔ.weierstrassCurveFLT_Δ_ne_zero⟩
  have hjE : L.weierstrassCurveFLT.j = E.j := by
    rw [← hj, L.jLattice_eq_c₄_pow_three_div_Δ, WeierstrassCurve.j, div_eq_mul_inv, mul_comm,
      Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
  exact ⟨L, WeierstrassCurve.exists_variableChange_of_j_eq L.weierstrassCurveFLT E hjE⟩
