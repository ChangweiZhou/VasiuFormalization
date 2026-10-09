/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see LICENSE, NOTICE and ATTRIBUTION.md in this directory.
Adapted from anthropics/fermats-last-theorem commit
6e837e75355538c7f80bab5b956861e86c4eacc2, upstream
P2M/Sol/S_WeierstrassCurve_nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed.lean.
Source lines: 13-23 (complete solution).
Modified 2026-10-09: use the local generic group-structure proof and accepted
torsion-cardinality port, expand the donor base-change notation, and remove
the P2M wrapper and broad Mathlib import. All mathematical hypotheses are preserved.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionStructure
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionCardinality

set_option autoImplicit false

namespace VasiuFLT.DivisionPolynomialTorsion

/-- Over an algebraically closed field, prime-to-characteristic torsion of the
base-changed elliptic curve admits an additive basis with two `ZMod n` factors. -/
theorem nonempty_torsionBy_addEquiv_zmod_prod_of_isAlgClosed
    {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    Nonempty (ZMod n × ZMod n ≃+ Submodule.torsionBy ℤ (W.baseChange K).toAffine.Point n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  refine VasiuFLT.nonempty_zmod_prod_addEquiv_torsionBy_of_card_torsionBy_eq_sq hn0 ?_
  intro d hd
  have hdK : (d : K) ≠ 0 := by
    obtain ⟨c, rfl⟩ := hd
    intro h; apply hn; push_cast; rw [h, zero_mul]
  exact card_torsion_of_isAlgClosed W hdK

end VasiuFLT.DivisionPolynomialTorsion
