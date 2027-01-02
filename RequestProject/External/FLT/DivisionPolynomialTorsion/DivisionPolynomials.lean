/-
Adapted from anthropics/fermats-last-theorem, Apache-2.0.
Pinned commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
Upstream path: Definitions/Def_WeierstrassCurve_EDSEngine.lean
Upstream lines: 1182-1271
Modified 2026-10-08: Split into bounded modules; replace compatibility import with Mathlib 4.28 aliases.
Copyright/attribution notices: LICENSE, NOTICE, ATTRIBUTION.md in this directory.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.UniversalCurve

section PortEllSequenceDivisionPolys

open Polynomial
open scoped Polynomial.Bivariate

local macro "C_simp" : tactic =>
  `(tactic| simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow])

namespace WeierstrassCurve

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)

noncomputable section

def invarFLT : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

def ψcFLT : ℤ → R[X][Y] := compl₂EDS_FLT W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

open Affine (polynomial polynomialX polynomialY negPolynomial)
open EllSequenceFLT

lemma C_Ψ₃_eq_FLT :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * polynomialX W - CC W.a₁ ^ 2 * polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, polynomial, polynomialX, ψ₂, polynomialY, b₂, b₄, b₆, b₈, CC]; C_simp; ring

lemma preΨ₄_add_Ψ₂Sq_sq_FLT : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invarFLT * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invarFLT, Ψ₃]
  linear_combination (norm := (C_simp; ring_nf)) congr(C $W.b_relation) * (@X R _) ^ 2

lemma preΨ₄_add_ψ₂_pow_four_FLT : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invarFLT * W.Ψ₃) + 8 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq,
    ← add_assoc, ← C_pow, ← C_add, preΨ₄_add_Ψ₂Sq_sq_FLT]; C_simp; ring

lemma φ_mul_ψ_FLT (n : ℤ) : W.φ n * W.ψ n = C X * W.ψ n ^ 3 - invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, invarDenom]; ring

protected def ωeFLT (n : ℤ) : R[X][Y] :=
  redInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - compl₂EDSAux_FLT W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

lemma ωe_spec_FLT (n : ℤ) :
    2 * W.ωeFLT n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψcFLT n := by
  have hψ : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl
  rw [ψcFLT, compl₂EDS_eq_redInvarNum_sub, redInvar_normEDS_FLT, preΨ₄_add_ψ₂_pow_four_FLT,
    mul_assoc (C _), φ_mul_ψ_FLT, hψ, invarDenom_eq_redInvarDenom_mul, WeierstrassCurve.ωeFLT, ← hψ,
    invarFLT, b₂, b₄, ψ₂, Affine.polynomialY, Affine.polynomialX, Affine.negPolynomial]
  C_simp; ring

lemma two_mul_ωe_FLT (n : ℤ) :
    2 * W.ωeFLT n = W.ψcFLT n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ωe_spec_FLT]; abel

lemma ψc_spec_FLT (n : ℤ) : W.ψ n * W.ψcFLT n = W.ψ (2 * n) := normEDS_mul_compl₂EDS_FLT _ _ _ _

@[simp] lemma ωe_zero_FLT : W.ωeFLT 0 = 1 := by simp [WeierstrassCurve.ωeFLT]

@[simp] lemma ωe_one_FLT : W.ωeFLT 1 = Y := by simp [WeierstrassCurve.ωeFLT, ψ₂, ← Affine.Y_sub_polynomialY]

@[simp] lemma ψc_neg_FLT (n : ℤ) : W.ψcFLT (-n) = W.ψcFLT n := by simp [ψcFLT]

end

section Map

variable (f : R →+* S)

lemma map_ψc_FLT (n : ℤ) : (W.map f).ψcFLT n = (W.ψcFLT n).map (mapRingHom f) := by
  simp only [ψcFLT, ← coe_mapRingHom, map_compl₂EDS_FLT, map_ψ₂, map_Ψ₃, map_preΨ₄]
  simp only [coe_mapRingHom, map_C]

lemma map_invar_FLT : (W.map f).invarFLT = W.invarFLT.map f := by
  simp only [invarFLT, map_b₂, map_b₄]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_C, map_X]

open Affine EllSequenceFLT in
lemma map_ωe_FLT (n : ℤ) : (W.map f).ωeFLT n = (W.ωeFLT n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ωeFLT, ← coe_mapRingHom, map_add, map_sub, map_mul, map_redInvarDenom,
    map_compl₂EDSAux, map_polynomial, map_polynomialX, map_polynomialY, map_negPolynomial,
    map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]; simp

end Map

end WeierstrassCurve

end PortEllSequenceDivisionPolys
