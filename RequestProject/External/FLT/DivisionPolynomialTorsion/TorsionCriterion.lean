/-
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
Upstream path: P2M/Sol/S_WeierstrassCurve_Affine_Point_nsmul_some_eq_zero_iff_eval_prePsi.lean
Modified 2026-10-08: use the checked local EDS theorem directly, give the
public result a project namespace, and omit donor pipeline/simp attributes.
See LICENSE, NOTICE, and ATTRIBUTION.md in this directory.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.EDSEngine

namespace VasiuFLT.DivisionPolynomialTorsion

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Polynomial
open scoped Polynomial.Bivariate

theorem nsmul_some_eq_zero_iff_eval_prePsi {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} (hn : Odd n) {x y : F} (h : W.toAffine.Nonsingular x y) :
    n • Point.some (x := x) (y := y) h = 0 ↔ (W.preΨ' n).eval x = 0 := by
  rw [← natCast_zsmul, WeierstrassCurve.smul_eq_zero_iff_evalEval_ψ_FLT W h (n : ℤ)]

  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp (Affine.CoordinateRing.mk_ψ W (n : ℤ))
  have h0 : (W.toAffine.polynomial).evalEval x y = 0 := h.1
  have h1 := congrArg (evalEval x y) hp
  rw [evalEval_sub, evalEval_mul, h0, zero_mul, sub_eq_zero] at h1
  rw [h1, Ψ_ofNat, if_neg (Nat.not_even_iff_odd.mpr hn), mul_one, evalEval_C]

end VasiuFLT.DivisionPolynomialTorsion
