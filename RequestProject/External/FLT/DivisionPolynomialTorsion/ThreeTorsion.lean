/-
Concrete field-valued consequences of the Apache-2.0 Anthropic FLT port.
Added 2026-10-08. These results concern actual Mathlib affine-point torsion.
They do not identify any scheme over an arbitrary base ring.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionCardinality
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionCriterion

namespace VasiuFLT.DivisionPolynomialTorsion

open WeierstrassCurve WeierstrassCurve.Affine

theorem card_three_torsion_of_isAlgClosed
    {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic]
    (h3 : (3 : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (W.baseChange K).toAffine.Point (3 : ℤ)) = 9 := by
  simpa using! card_torsion_of_isAlgClosed W (n := 3) h3

theorem three_nsmul_some_eq_zero_iff_eval_prePsi
    {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] {x y : F} (h : W.toAffine.Nonsingular x y) :
    (3 : ℕ) • Point.some (x := x) (y := y) h = 0 ↔ (W.preΨ' 3).eval x = 0 :=
  nsmul_some_eq_zero_iff_eval_prePsi W (by decide : Odd (3 : ℕ)) h

end VasiuFLT.DivisionPolynomialTorsion
