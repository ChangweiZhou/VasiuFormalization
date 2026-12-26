import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.LeadingTerm
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Coordinates
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.XRatFunc

/-!
# Vélu's isogeny is normalised up to sign (for CM-4e(v'))

Let `φ : W → W/Φ` be Vélu's isogeny and `φ^*ω' = c ω`, `c ≠ 0`, with `2 ≠ 0` in the base field.
Then `c² = 1`. Indeed `x ∘ φ = veluX = N(x)/D(x)` with `D` monic, `veluX − x` vanishes at infinity
(TauCeti `infinityPlace_veluX_sub_genericX_lt_one`), so `N − X·D` has degree less than `deg D`,
the leading coefficient of `N` is `1`, and TauCeti's `leadingCoeff_num_xRatFunc_mul_sq` gives
`c² = 1`.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
  (Φ : AddSubgroup (W⁄F).toAffine.Point) [Finite Φ]

theorem aeval_genericX (p : F[X]) :
    aeval (genericX W) p = algebraMap F[X] W.FunctionField p := by
  rw [genericX_eq_algebraMap,
    show algebraMap F[X] W.FunctionField X = IsScalarTower.toAlgHom F F[X] W.FunctionField X
      from rfl, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]
  rfl

/-- The numerator of the `x`-rational function of Vélu's isogeny is monic. -/
theorem leadingCoeff_num_xRatFunc_veluIsogeny (h2 : (2 : F) ≠ 0) {c : F}
    (hc : (veluIsogeny W Φ).pullbackDifferential (invariantDifferential (veluCurve W Φ).toAffine) =
      c • invariantDifferential W) (hc0 : c ≠ 0) :
    (veluIsogeny W Φ).xRatFunc.num.leadingCoeff = 1 := by
  set φ := veluIsogeny W Φ
  set N := φ.xRatFunc.num
  set D := φ.xRatFunc.denom
  have hD : D.Monic := φ.xRatFunc.monic_denom
  have hN : N.natDegree = D.natDegree + 1 := natDegree_num_xRatFunc_eq_succ_of_eq_smul hc hc0 h2
  have hD0 : D ≠ 0 := hD.ne_zero
  have hDv := infinityPlace_algebraMap_polynomial (W := W) hD0
  have hDa : algebraMap F[X] W.FunctionField D ≠ 0 := by
    intro h; rw [h, map_zero] at hDv; exact WithZero.exp_ne_zero hDv.symm
  have hfx := fieldPullback_genericX_eq_aeval_div φ
  rw [fieldPullback_veluIsogeny_genericX, aeval_genericX, aeval_genericX] at hfx
  have hlt := infinityPlace_veluX_sub_genericX_lt_one W Φ
  set Q : F[X] := N - X * D with hQ
  have hdiff : veluX W Φ - genericX W =
      algebraMap F[X] W.FunctionField Q / algebraMap F[X] W.FunctionField D := by
    rw [hfx, genericX_eq_algebraMap, hQ, map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hDa]
  have hXD : (X * D).natDegree = D.natDegree + 1 := by
    rw [natDegree_mul X_ne_zero hD0, natDegree_X, add_comm]
  have hND : N = X * D + Q := by rw [hQ]; ring
  by_cases hQ0 : Q = 0
  · rw [hND, hQ0, add_zero, (monic_X.mul hD).leadingCoeff]
  · have hQv := infinityPlace_algebraMap_polynomial (W := W) hQ0
    rw [hdiff, map_div₀, hQv, hDv, ← WithZero.exp_sub, ← WithZero.exp_zero,
      WithZero.exp_lt_exp] at hlt
    have hdeg : Q.natDegree < (X * D).natDegree := by rw [hXD]; omega
    rw [hND, leadingCoeff_add_of_degree_lt' (degree_lt_degree hdeg),
      (monic_X.mul hD).leadingCoeff]

/-- **Vélu's isogeny is normalised up to sign**: `c² = 1`. -/
theorem sq_eq_one_of_veluIsogeny (h2 : (2 : F) ≠ 0) {c : F}
    (hc : (veluIsogeny W Φ).pullbackDifferential (invariantDifferential (veluCurve W Φ).toAffine) =
      c • invariantDifferential W) (hc0 : c ≠ 0) : c ^ 2 = 1 := by
  have h := leadingCoeff_num_xRatFunc_mul_sq hc hc0 h2
  rwa [leadingCoeff_num_xRatFunc_veluIsogeny W Φ h2 hc hc0, one_mul] at h

end VasiuICM.TauCetiBridge
