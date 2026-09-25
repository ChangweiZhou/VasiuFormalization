import RequestProject.Vasiu.UniformTrisection
import RequestProject.Foundations.CubeRootExtension

/-!
# The uniform trisection step as a finite étale algebra

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Let `B` be a commutative ring with `3`
invertible, `ω ∈ B` (`ω² + ω + 1 = 0`), and a section `R = (x_R, y_R)` of the scaled curve
`Y² + 3αXY + (α³ - 1)Y = X³` (scaled coordinates `X_R = λ²x_R`, `Y_R = λ³y_R`) with `Y_R` a unit.
The **trisection algebra**

`Tri = B[u]/(u³ - Y_R)[v]/(v³ - rad(u, t))`,  `t = X_R u⁻¹`,  `rad = -ω L_ω² L_{ω²}`,

is finite, free and étale over `B`, surjective on spectra (`tri_etale`, `tri_finite`,
`tri_free`, `tri_comap_surjective`), and at every field-valued point it carries a point `P'`
with `3 • P' = R` (`fibre_trisect`).  Nothing here refers to the level: the same algebra is the
step `Y(3ⁿ) → Y(3ⁿ⁺¹)` for each basis vector.
-/

namespace VasiuICM
namespace UniformTrisection

open CubeRootExtension TripleFormula WeierstrassCurve WeierstrassCurve.Affine

variable {B : Type} [CommRing B] (al w XR YR : B)

/-- `B[u]/(u³ - Y_R)`. -/
abbrev Tri1 : Type := CubeRootExtension.Ext YR

/-- The first cube root `u`, `u³ = Y_R`. -/
noncomputable def uu : Tri1 YR := CubeRootExtension.root YR

variable (hY : IsUnit YR)

/-- `u⁻¹ = u² Y_R⁻¹`. -/
noncomputable def uInv : Tri1 YR := uu YR ^ 2 * algebraMap B (Tri1 YR) ↑hY.unit⁻¹

theorem uu_mul_uInv : uu YR * uInv YR hY = 1 := by
  rw [uInv, ← mul_assoc, ← pow_succ', uu, root_pow, ← map_mul, IsUnit.mul_val_inv, map_one]

/-- `t = X_R u⁻¹`. -/
noncomputable def tt : Tri1 YR := algebraMap B (Tri1 YR) XR * uInv YR hY

/-- `B[u]/(u³ - Y_R)[v]/(v³ - rad)`. -/
abbrev Tri : Type :=
  CubeRootExtension.Ext (rad (algebraMap B (Tri1 YR) al) (algebraMap B (Tri1 YR) w) (uu YR)
    (tt XR YR hY))

/-- The second cube root `v`. -/
noncomputable def vv : Tri al w XR YR hY := CubeRootExtension.root _

variable {al w XR YR}

theorem ut_eq : uu YR * tt XR YR hY = algebraMap B (Tri1 YR) XR := by
  rw [tt, mul_left_comm, uu_mul_uInv, mul_one]

/-- The cube-root curve `t³ = u³ + 3αut + α³ - 1`, from the equation of `R`. -/
theorem tt_cube (hR : YR ^ 2 + 3 * al * XR * YR + (al ^ 3 - 1) * YR = XR ^ 3) :
    tt XR YR hY ^ 3 = uu YR ^ 3 + 3 * algebraMap B (Tri1 YR) al * uu YR * tt XR YR hY +
      (algebraMap B (Tri1 YR) al ^ 3 - 1) := by
  have hR' := congrArg (algebraMap B (Tri1 YR)) hR
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] at hR'
  have hu3 : uu YR ^ 3 = algebraMap B (Tri1 YR) YR := root_pow YR
  have hut := ut_eq (XR := XR) hY
  have key : uu YR ^ 3 * (tt XR YR hY ^ 3 - (uu YR ^ 3 +
      3 * algebraMap B (Tri1 YR) al * uu YR * tt XR YR hY +
      (algebraMap B (Tri1 YR) al ^ 3 - 1))) = 0 := by
    have hE : uu YR ^ 3 * (tt XR YR hY ^ 3 - (uu YR ^ 3 +
        3 * algebraMap B (Tri1 YR) al * uu YR * tt XR YR hY +
        (algebraMap B (Tri1 YR) al ^ 3 - 1))) =
        (uu YR * tt XR YR hY) ^ 3 - (uu YR ^ 3) ^ 2 -
          3 * algebraMap B (Tri1 YR) al * (uu YR * tt XR YR hY) * uu YR ^ 3 -
          (algebraMap B (Tri1 YR) al ^ 3 - 1) * uu YR ^ 3 := by ring
    rw [hE, hut, hu3]; linear_combination -hR'
  have hinv := uu_mul_uInv YR hY
  linear_combination uInv YR hY ^ 3 * key - (tt XR YR hY ^ 3 - (uu YR ^ 3 +
      3 * algebraMap B (Tri1 YR) al * uu YR * tt XR YR hY +
      (algebraMap B (Tri1 YR) al ^ 3 - 1))) *
    (1 + uu YR * uInv YR hY + (uu YR * uInv YR hY) ^ 2) * hinv

/-- `L₁ L_ω L_{ω²} = -1` on the cube-root curve. -/
theorem L_prod {S : Type*} [CommRing S] {a w u t : S} (hw : w ^ 2 + w + 1 = 0)
    (ht : t ^ 3 = u ^ 3 + 3 * a * u * t + (a ^ 3 - 1)) :
    (t - u - a) * (t - w * u - a * w ^ 2) * (t - w ^ 2 * u - a * w) = -1 := by
  linear_combination (-a ^ 3 * w + a ^ 3 + a ^ 2 * t * w - a ^ 2 * u * w ^ 2 - a * t ^ 2 +
    a * t * u * w ^ 2 - a * t * u * w + 3 * a * t * u - a * u ^ 2 * w ^ 2 - t ^ 2 * u +
    t * u ^ 2 * w - u ^ 3 * w + u ^ 3) * hw + ht

/-- The second radicand is a unit. -/
theorem rad_isUnit {S : Type*} [CommRing S] {a w u t : S} (hw : w ^ 2 + w + 1 = 0)
    (ht : t ^ 3 = u ^ 3 + 3 * a * u * t + (a ^ 3 - 1)) : IsUnit (rad a w u t) := by
  have hL := L_prod hw ht
  have h1 : IsUnit (t - w * u - a * w ^ 2) :=
    IsUnit.of_mul_eq_one (-((t - u - a) * (t - w ^ 2 * u - a * w))) (by linear_combination -hL)
  have h2 : IsUnit (t - w ^ 2 * u - a * w) :=
    IsUnit.of_mul_eq_one (-((t - u - a) * (t - w * u - a * w ^ 2))) (by linear_combination -hL)
  have hw' : IsUnit (-w) := IsUnit.of_mul_eq_one (w + 1) (by linear_combination -hw)
  exact (hw'.mul (h1.pow 2)).mul h2

section Etale

variable (h3 : IsUnit (3 : B)) (hw : w ^ 2 + w + 1 = 0)
  (hR : YR ^ 2 + 3 * al * XR * YR + (al ^ 3 - 1) * YR = XR ^ 3)
include h3 hw hR

omit h3 in
theorem rad_isUnit_tri :
    IsUnit (rad (algebraMap B (Tri1 YR) al) (algebraMap B (Tri1 YR) w) (uu YR) (tt XR YR hY)) :=
  rad_isUnit (by rw [← map_pow, ← map_one (algebraMap B (Tri1 YR)), ← map_add, ← map_add, hw,
    map_zero]) (tt_cube hY hR)

omit hw hR in
theorem three_isUnit_tri1 : IsUnit (3 : Tri1 YR) := by
  simpa using h3.map (algebraMap B (Tri1 YR))


/-- **The trisection algebra is étale over `B`.** -/
theorem tri_etale : Algebra.Etale B (Tri al w XR YR hY) := by
  haveI : Algebra.Etale B (Tri1 YR) := CubeRootExtension.etale YR h3 hY
  haveI : Algebra.Etale (Tri1 YR) (Tri al w XR YR hY) :=
    CubeRootExtension.etale _ (three_isUnit_tri1 (YR := YR) h3) (rad_isUnit_tri hY hw hR)
  exact Algebra.Etale.comp B (Tri1 YR) (Tri al w XR YR hY)

omit h3 hw hR in
/-- **The trisection algebra is finite** (free of rank `9`). -/
theorem tri_finite : Module.Finite B (Tri al w XR YR hY) :=
  Module.Finite.trans (Tri1 YR) _

omit h3 hw hR in
theorem tri_free : Module.Free B (Tri al w XR YR hY) := Module.Free.trans (S := Tri1 YR)

omit h3 hw hR in
/-- **Surjective on spectra.** -/
theorem tri_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (Tri al w XR YR hY))) := by
  rw [IsScalarTower.algebraMap_eq B (Tri1 YR) (Tri al w XR YR hY), PrimeSpectrum.comap_comp]
  exact (CubeRootExtension.comap_surjective _).comp (CubeRootExtension.comap_surjective _)
end Etale

/-! ## The fibrewise trisection -/

section Fibre

variable {F : Type*} [Field F] [DecidableEq F]

/-- `u` in `Tri`. -/
noncomputable def u2 : Tri al w XR YR hY := algebraMap (Tri1 YR) (Tri al w XR YR hY) (uu YR)

theorem map_rad {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (a w u t : S) :
    f (rad a w u t) = rad (f a) (f w) (f u) (f t) := by
  simp only [rad, map_mul, map_neg, map_pow, map_sub]

/-- **Fibrewise trisection.**  At a field-valued point `φ` of `Tri` over which `R` has scaled
coordinates `(λ²x_R, λ³y_R)`, the point `P'` built from `φ(u)`, `φ(v)` satisfies
`3 • P' = R`. -/
theorem fibre_trisect (φ : Tri al w XR YR hY →+* F) (h3 : (3 : F) ≠ 0) {a1 a3 lam xR yR : F}
    (hl : lam ≠ 0) (hA1 : lam * a1 = 3 * φ (algebraMap B _ al))
    (hA3 : lam ^ 3 * a3 = φ (algebraMap B _ al) ^ 3 - 1)
    (hA3ne : φ (algebraMap B _ al) ^ 3 - 1 ≠ 0) (hw : w ^ 2 + w + 1 = 0)
    (hX : φ (algebraMap B _ XR) = lam ^ 2 * xR) (hYR : φ (algebraMap B _ YR) = lam ^ 3 * yR)
    (hRn : (W a1 a3).toAffine.Nonsingular xR yR) (hDR : 2 * yR + a1 * xR + a3 ≠ 0) :
    ∃ hP : (W a1 a3).toAffine.Nonsingular
        (xP (φ (algebraMap B _ al)) (φ (algebraMap B _ w)) (φ (u2 hY))
          (lam ^ 2 * xR / φ (u2 hY)) (φ (vv al w XR YR hY)) / lam ^ 2)
        (yP (φ (algebraMap B _ al)) (φ (algebraMap B _ w)) (φ (u2 hY))
          (lam ^ 2 * xR / φ (u2 hY)) (φ (vv al w XR YR hY)) / lam ^ 3),
      3 • Point.some hP = Point.some hRn := by
  set ψ1 : Tri1 YR →+* F := φ.comp (algebraMap (Tri1 YR) (Tri al w XR YR hY)) with hψ1
  have hsc : ∀ b : B, ψ1 (algebraMap B (Tri1 YR) b) = φ (algebraMap B _ b) := fun b => by
    rw [hψ1, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hu : φ (u2 hY) ^ 3 = lam ^ 3 * yR := by
    rw [← map_pow, u2, ← map_pow, show uu YR ^ 3 = algebraMap B (Tri1 YR) YR from root_pow YR,
      ← IsScalarTower.algebraMap_apply, hYR]
  have hyR : yR ≠ 0 := by
    intro h0
    have := (hY.map (algebraMap B (Tri al w XR YR hY))).map φ
    rw [hYR, h0, mul_zero] at this
    exact not_isUnit_zero this
  have hu0 : φ (u2 hY) ≠ 0 := by
    intro h0; rw [h0] at hu
    exact mul_ne_zero (pow_ne_zero 3 hl) hyR (by rw [← hu]; ring)
  have hinv : φ (u2 hY) * ψ1 (uInv YR hY) = 1 := by
    rw [u2, hψ1, RingHom.comp_apply, ← map_mul, ← map_mul, uu_mul_uInv, map_one, map_one]
  have htt : ψ1 (tt XR YR hY) = lam ^ 2 * xR / φ (u2 hY) := by
    show ψ1 (algebraMap B (Tri1 YR) XR * uInv YR hY) = _
    rw [map_mul, hsc, hX, eq_div_iff hu0, mul_assoc, mul_comm (ψ1 _), hinv, mul_one]
  have hv : φ (vv al w XR YR hY) ^ 3 = rad (φ (algebraMap B _ al)) (φ (algebraMap B _ w))
      (φ (u2 hY)) (lam ^ 2 * xR / φ (u2 hY)) := by
    rw [← map_pow, vv, root_pow, ← RingHom.comp_apply, ← hψ1, map_rad, hsc, hsc, htt]
    rfl
  have hwF : φ (algebraMap B _ w) ^ 2 + φ (algebraMap B _ w) + 1 = 0 := by
    rw [← map_pow, ← map_pow, ← map_one φ, ← map_one (algebraMap B _), ← map_add, ← map_add,
      ← map_add, ← map_add, hw, map_zero, map_zero]
  exact three_nsmul_trisect h3 hl hA1 hA3 hA3ne hwF hRn hyR hDR hu hv

end Fibre

end UniformTrisection
end VasiuICM
