import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic

/-!
# The `y`-coordinate of an isogeny from its `x`-coordinate and its differential constant

For an isogeny `φ : W → W` of a curve `y² = x³ + a₂x² + a₄x + a₆` (`a₁ = a₃ = 0`) over a field of
characteristic zero, write `x ∘ φ = N(x) / D(x)` and `φ^*ω = c ω`. Then

  `y ∘ φ = (N' D - N D')(x) / D(x)² · y / c`,

because `ω = dx / (2y)` and `d(N / D) = (N' D - N D') / D² dx`. This is part of step (i-b3) of
CM-4e in the CM main theorem plan: it puts `y ∘ [α]` over the field of definition of `x ∘ [α]`
and of `c`.
-/

set_option backward.isDefEq.respectTransparency true

open Polynomial TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

namespace VasiuICM.TauCetiBridge

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve.Affine F} [W.IsElliptic]

theorem aeval_genericX_ne_zero {p : F[X]} (hp : p ≠ 0) : aeval (genericX W) p ≠ 0 := by
  intro h
  exact (transcendental_genericX W) ⟨p, hp, h⟩

/-- **The `y`-coordinate of an isogeny.** -/
theorem fieldPullback_genericY_eq (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) (φ : Isogeny W W)
    {N D : F[X]} (hD : D ≠ 0)
    (hu : φ.fieldPullback (genericX W) = aeval (genericX W) N / aeval (genericX W) D)
    {c : F} (hc0 : c ≠ 0)
    (hc : φ.pullbackDifferential (invariantDifferential W) = c • invariantDifferential W) :
    φ.fieldPullback (genericY W) =
      aeval (genericX W) (derivative N * D - N * derivative D) / aeval (genericX W) D ^ 2 *
        genericY W / algebraMap F W.FunctionField c := by
  set x := genericX W
  set y := genericY W
  set v := φ.fieldPullback y
  have hDx := aeval_genericX_ne_zero (W := W) hD
  have hy0 : y ≠ 0 := genericY_ne_zero W
  have hv0 : v ≠ 0 := (_root_.map_ne_zero φ.fieldPullback).2 hy0
  have hden : invariantDifferentialDenom W = 2 * y := by
    rw [invariantDifferentialDenom_def, ha₁, ha₃, map_zero, zero_mul, add_zero, add_zero]
  have hden' : φ.fieldPullback (invariantDifferentialDenom W) = 2 * v := by
    rw [hden, map_mul, map_ofNat]
  set dx := KaehlerDifferential.D F W.FunctionField x
  have hdx0 : dx ≠ 0 := by
    intro h0
    apply invariantDifferential_ne_zero W
    rw [invariantDifferential_def]
    change _ • dx = 0
    rw [h0, smul_zero]
  -- `d(N(x) / D(x)) = R(x) dx`
  have hdu : KaehlerDifferential.D F W.FunctionField (aeval x N / aeval x D) =
      (aeval x (derivative N * D - N * derivative D) / aeval x D ^ 2) • dx := by
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, smul_smul, smul_smul,
      ← sub_smul, smul_smul]
    congr 1
    rw [map_sub, map_mul, map_mul]
    field_simp
  -- pull back `ω = (2y)⁻¹ dx`
  have hω := hc
  rw [invariantDifferential_def, pullbackDifferential_smul, pullbackDifferential_D, hu, hdu,
    map_inv₀, hden', hden, smul_smul] at hω
  change ((2 * v)⁻¹ * _) • dx = (c • ((2 * y)⁻¹ • dx)) at hω
  rw [← algebraMap_smul W.FunctionField c ((2 * y)⁻¹ • dx), smul_smul] at hω
  have hcoef := smul_left_injective W.FunctionField hdx0 hω

  have hc' : algebraMap F W.FunctionField c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hD2 : aeval x D ^ 2 ≠ 0 := pow_ne_zero _ hDx
  have h2 : aeval x (derivative N * D - N * derivative D) * y =
      v * algebraMap F W.FunctionField c * aeval x D ^ 2 := by
    have h2ne : (2 : W.FunctionField) ≠ 0 := by
      have h := (_root_.map_ne_zero (algebraMap F W.FunctionField)).2 (two_ne_zero (α := F))
      rwa [map_ofNat] at h
    have h' := hcoef
    field_simp at h'
    rw [div_eq_iff hD2] at h'
    linear_combination h'
  rw [eq_div_iff hc', div_mul_eq_mul_div, eq_div_iff hD2]
  linear_combination -h2

end VasiuICM.TauCetiBridge
