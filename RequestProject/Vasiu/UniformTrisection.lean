import RequestProject.Vasiu.UniformTrisectionIsogenyChecks
import RequestProject.Vasiu.UniformTrisectionSlopeCheck
import RequestProject.Vasiu.UniformTrisectionGeneric

/-!
# The uniform trisection step

Iteration 3, track B (`docs/ITERATION_03_LOG.md`).  Let `E : y² + a₁xy + a₃y = x³` be a
level-three curve over a field with `ω` (`ω² + ω + 1 = 0`), `3 ≠ 0`, and a scaling `λ` with
`λa₁ = 3α`, `λ³a₃ = α³ - 1 ≠ 0` (for the standard model `λ = 3/f`, `f³ = a₁³ - 27a₃`).  For an
affine point `R = (x_R, y_R)` with `y_R ≠ 0` and `2y_R + a₁x_R + a₃ ≠ 0` (i.e. `R ≠ (0,0)` and `R`
not `2`-torsion), choose cube roots

`u³ = λ³y_R`,  `t = λ²x_R/u`,  `v³ = -ω L_ω² L_{ω²}`  (`L_ζ = t - ζu - αζ²`).

Then the point `P' = (X'/λ², Y'/λ³)` of `UniformTrisectionData` lies on `E` and
**`3 • P' = R`** (`three_nsmul_trisect`).  Nothing about `R` beyond these open conditions is used:
the same two Kummer steps trisect *any* such section, which is the reusable step
`Y(3ⁿ) → Y(3ⁿ⁺¹)`.

The proof factors `[3] = φ̂ ∘ φ` through the `3`-isogeny `φ` with kernel `⟨(0,0)⟩`:
`φ(P') = Q' = (x_q, y_q)` is `v`-free (`check_phiX`, `check_phiY`), and `φ̂(Q') = R` is a small
ring identity on the cube-root curve `t³ = u³ + 3αut + α³ - 1` (`xq_trisect`, `yq_trisect`).
The generic identities of `UniformTrisectionGeneric` then give the tripling numerators, and
`TripleFormula.three_nsmul_eq` concludes.
-/

namespace VasiuICM
namespace UniformTrisection

open PolyNormalForm TripleFormula WeierstrassCurve WeierstrassCurve.Affine

section Ring

variable {S : Type*} [CommRing S]

/-- The second radicand `-ω L_ω² L_{ω²}`. -/
def rad (al w u t : S) : S := -w * (t - w * u - al * w ^ 2) ^ 2 * (t - w ^ 2 * u - al * w)

/-- `x(Q') = 3(u² + ut + t² + α(t - u))`. -/
def xq (al u t : S) : S := 3 * (u ^ 2 + u * t + t ^ 2 + al * (t - u))

/-- `y(Q')`. -/
def yq (al u t : S) : S :=
  4 * al ^ 3 - 4 + 9 * al ^ 2 * u - 9 * al * u ^ 2 + 9 * al * u * t + 9 * u ^ 3 + 9 * u ^ 2 * t +
    9 * u * t ^ 2

variable {al w u t v : S}

theorem relV_eval (hw : w ^ 2 + w + 1 = 0) (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    ev4 al w u t (relV.headD []) = rad al w u t := by
  simp only [relV, List.headD, ev4, ev3, ev2, ev1, peval, rad]
  push_cast
  linear_combination
    (-(al ^ 3 * w ^ 4 - al ^ 3 * w ^ 3 + al ^ 3 * w - al ^ 3 - al ^ 2 * t * w ^ 3 -
      al ^ 2 * t * w ^ 2 + 2 * al ^ 2 * t * w - al ^ 2 * t + al ^ 2 * u * w ^ 5 -
      al ^ 2 * u * w ^ 4 + 2 * al ^ 2 * u * w ^ 3 - al ^ 2 * u * w ^ 2 - al ^ 2 * u * w +
      2 * al ^ 2 * u + 2 * al * t ^ 2 * w - al * t ^ 2 - 2 * al * t * u * w ^ 3 +
      2 * al * u ^ 2 * w ^ 4 - 2 * al * u ^ 2 * w ^ 3 + al * u ^ 2 * w ^ 2 + al * u ^ 2 * w -
      2 * al * u ^ 2 + t ^ 2 * u * w + t ^ 2 * u - 2 * t * u ^ 2 * w ^ 2 + t * u ^ 2 * w +
      t * u ^ 2 + u ^ 3 * w ^ 3 - u ^ 3 * w ^ 2 + u ^ 3)) * hw + w * ht

/-- `L₁ L_ω L_{ω²} = -1` on the cube-root curve, in the form `(x_q + 3α²)(t - u - α) = -3`. -/
theorem xq_add_mul (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    (xq al u t + 3 * al ^ 2) * (t - u - al) = -3 := by
  simp only [xq]; linear_combination 3 * ht

/-- `x(φ̂(Q')) = x(R)`. -/
theorem xq_trisect (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    n2 al (xq al u t) - 6 * al ^ 2 * (xq al u t + 3 * al ^ 2) ^ 2 =
      9 * (u * t) * (xq al u t + 3 * al ^ 2) ^ 2 := by
  simp only [n2, xq]; linear_combination (27*t^3 + 81*t^2*al + 81*t*al^2 - 27*u^3 + 81*u^2*al - 81*u*al^2 + 54*al^3 - 27) * ht

/-- `y(φ̂(Q')) = y(R)`. -/
theorem yq_trisect (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1)) :
    hy al (xq al u t) (yq al u t) = 27 * u ^ 3 * (xq al u t + 3 * al ^ 2) ^ 3 := by
  simp only [hy, n2, xq, yq]; linear_combination (t^5*(243*u - 243*al) + t^4*(972*u^2 - 972*al^2) + t^3*(1701*u^3 + 243*u^2*al - 243*u*al^2 - 1701*al^3 + 243) + t^2*(1944*u^4 - 486*u^3*al + 486*u*al^3 + 486*u - 1944*al^4 + 972*al) + t*(1215*u^5 - 729*u^4*al + 243*u^3*al^2 - 243*u^2*al^3 + 486*u^2 + 729*u*al^4 + 729*u*al - 1215*al^5 + 972*al^2) + 486*u^6 - 972*u^5*al + 972*u^4*al^2 + 243*u^3 - 972*u^2*al^4 + 486*u^2*al + 972*u*al^5 - 486*u*al^2 - 486*al^6 + 729*al^3 - 243) * ht

end Ring

section Eval

variable {S : Type*} [CommRing S] {al w u t v : S}

/-- The trisection point `P' = (X', Y')` in scaled coordinates, and the tangent numerator. -/
def xP (al w u t v : S) : S := ev5 al w u t v Xp
def yP (al w u t v : S) : S := ev5 al w u t v Yp
def muP (al w u t v : S) : S := ev5 al w u t v Mmu

variable (hw : w ^ 2 + w + 1 = 0) (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1))
  (hv : v ^ 3 = rad al w u t)
include hw ht hv

theorem sound : Sound o5 (ev5 al w u t v) :=
  sound5 al hw u ht (by rw [relV_eval hw ht]; exact hv)

omit hw ht hv in
theorem ev_atoms : ev5 al w u t v A1 = 3 * al ∧ ev5 al w u t v A3 = al ^ 3 - 1 ∧
    ev5 al w u t v XR = u * t ∧ ev5 al w u t v YR = u ^ 3 ∧
    (∀ p, ev5 al w u t v (k5 p) = ev1 al p) ∧
    ev5 al w u t v Xq = xq al u t ∧ ev5 al w u t v Yq = yq al u t := by
  refine ⟨?_, ?_, ?_, ?_, fun p => ?_, ?_, ?_⟩ <;>
    simp [A1, A3, XR, YR, k5, Xq, Yq, xq, yq, ev5, ev4, ev3, ev2, ev1, peval] <;> ring

/-- `P'` is on the scaled curve. -/
theorem onCurve : yP al w u t v ^ 2 + 3 * al * xP al w u t v * yP al w u t v +
    (al ^ 3 - 1) * yP al w u t v = xP al w u t v ^ 3 := by
  have s := sound hw ht hv
  have h := s.isZero _ check_onCurve
  obtain ⟨h1, h3, -, -, -, -, -⟩ := ev_atoms (al := al) (w := w) (u := u) (t := t) (v := v)
  simp only [sub5, s.add, s.mul, s.neg, h1, h3] at h
  simp only [xP, yP]; linear_combination h

/-- `x(φ(P')) = x_q`. -/
theorem phiX : mX al (xP al w u t v) = xP al w u t v ^ 2 * xq al u t := by
  have s := sound hw ht hv
  have h := s.isZero _ check_phiX
  obtain ⟨h1, h3, -, -, -, hq, -⟩ := ev_atoms (al := al) (w := w) (u := u) (t := t) (v := v)
  simp only [sub5, s.add, s.mul, s.neg, h1, h3, hq] at h
  simp only [xP, mX]; linear_combination h

/-- `y(φ(P')) = y_q`. -/
theorem phiY : ynum al (xP al w u t v) (yP al w u t v) = xP al w u t v ^ 3 * yq al u t := by
  have s := sound hw ht hv
  have h := s.isZero _ check_phiY
  obtain ⟨-, -, -, -, hk, -, hq⟩ := ev_atoms (al := al) (w := w) (u := u) (t := t) (v := v)
  simp only [sub5, s.add, s.mul, s.neg, hk, hq, ev1, peval] at h
  push_cast at h
  simp only [xP, yP, ynum]; linear_combination h

/-- The tangent numerator at `P'` over `D(R)`. -/
theorem slope : muP al w u t v * (2 * yP al w u t v + 3 * al * xP al w u t v + (al ^ 3 - 1)) =
    (3 * xP al w u t v * xP al w u t v - 3 * al * yP al w u t v) *
      (2 * u ^ 3 + 3 * al * (u * t) + (al ^ 3 - 1)) := by
  have s := sound hw ht hv
  have h := s.isZero _ check_slope
  obtain ⟨h1, h3, hX, hY, hk, -, -⟩ := ev_atoms (al := al) (w := w) (u := u) (t := t) (v := v)
  simp only [sub5, DR, s.add, s.mul, s.neg, h1, h3, hX, hY, hk, ev1, peval] at h
  push_cast at h
  simp only [xP, yP, muP]; linear_combination h

end Eval

section Field

variable {F : Type*} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem delta_W (a1 a3 : F) : (W a1 a3).Δ = a3 ^ 3 * (a1 ^ 3 - 27 * a3) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W_a₁, W_a₂, W_a₃, W_a₄, W_a₆]
  ring

/-- **Uniform trisection over a field.**  For `R = (x_R, y_R)` on `y² + a₁xy + a₃y = x³` with
`y_R ≠ 0` and `2y_R + a₁x_R + a₃ ≠ 0`, the two Kummer steps `u³ = λ³y_R`,
`v³ = -ω L_ω² L_{ω²}` (`t = λ²x_R/u`) produce a point `P'` with `3 • P' = R`. -/
theorem three_nsmul_trisect {a1 a3 lam al w u v xR yR : F}
    (h3 : (3 : F) ≠ 0) (hl : lam ≠ 0) (hA1 : lam * a1 = 3 * al)
    (hA3 : lam ^ 3 * a3 = al ^ 3 - 1) (hA3ne : al ^ 3 - 1 ≠ 0) (hw : w ^ 2 + w + 1 = 0)
    (hR : (W a1 a3).toAffine.Nonsingular xR yR) (hyR : yR ≠ 0)
    (hDR : 2 * yR + a1 * xR + a3 ≠ 0) (hu : u ^ 3 = lam ^ 3 * yR)
    (hv : v ^ 3 = rad al w u (lam ^ 2 * xR / u)) :
    ∃ hP : (W a1 a3).toAffine.Nonsingular (xP al w u (lam ^ 2 * xR / u) v / lam ^ 2)
        (yP al w u (lam ^ 2 * xR / u) v / lam ^ 3),
      3 • Point.some _ _ hP = Point.some _ _ hR := by
  set t := lam ^ 2 * xR / u with ht_def
  have hu0 : u ≠ 0 := by
    intro h; apply hyR
    have : lam ^ 3 * yR = 0 := by rw [← hu, h]; ring
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hl)
  have hut : u * t = lam ^ 2 * xR := by rw [ht_def]; field_simp
  -- the cube-root curve
  have ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1) := by
    have e := hR.left
    rw [equation_iff] at e
    simp only [W_a₁, W_a₂, W_a₃, W_a₄, W_a₆] at e
    have key : u ^ 3 * (t ^ 3 - (u ^ 3 + 3 * al * u * t + (al ^ 3 - 1))) = 0 := by
      have hE : u ^ 3 * (t ^ 3 - (u ^ 3 + 3 * al * u * t + (al ^ 3 - 1))) =
          (u * t) ^ 3 - (u ^ 3) ^ 2 - 3 * al * (u * t) * u ^ 3 - (al ^ 3 - 1) * u ^ 3 := by ring
      rw [hE, hut, hu]
      linear_combination (-lam ^ 6) * e + lam ^ 5 * xR * yR * hA1 + lam ^ 3 * yR * hA3
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 3 hu0)
    linear_combination this
  set X := xP al w u t v
  set Y := yP al w u t v
  have hc : Y ^ 2 + 3 * al * X * Y + (al ^ 3 - 1) * Y = X ^ 3 := onCurve hw ht hv
  have heq : Y ^ 2 + (lam * a1) * X * Y + (lam ^ 3 * a3) * Y = X ^ 3 := by
    rw [hA1, hA3]; linear_combination hc
  have hΔ : (W a1 a3).Δ ≠ 0 := by
    rw [delta_W]; intro h0
    have : 27 * (al ^ 3 - 1) ^ 3 = 0 := by
      have h12 : lam ^ 12 * (a3 ^ 3 * (a1 ^ 3 - 27 * a3)) =
          (lam ^ 3 * a3) ^ 3 * ((lam * a1) ^ 3 - 27 * (lam ^ 3 * a3)) := by ring
      rw [h0, mul_zero, hA1, hA3] at h12
      linear_combination -h12
    exact hA3ne (pow_eq_zero_iff (n := 3) (by norm_num) |>.mp
      ((mul_eq_zero.mp this).resolve_left (by
        have : (27 : F) = 3 ^ 3 := by norm_num
        rw [this]; exact pow_ne_zero 3 h3)))
  have hP : (W a1 a3).toAffine.Nonsingular (X / lam ^ 2) (Y / lam ^ 3) :=
    ((W a1 a3).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((equation_scaled_iff a1 a3 hl X Y).mpr heq)
  have hR' : (W a1 a3).toAffine.Nonsingular (lam ^ 2 * xR / lam ^ 2) (lam ^ 3 * yR / lam ^ 3) := by
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero 2 hl), mul_div_cancel_left₀ _ (pow_ne_zero 3 hl)]
  have hφ : mX al X = X ^ 2 * xq al u t := phiX hw ht hv
  have hq : xq al u t + 3 * al ^ 2 ≠ 0 := by
    intro h0; have := xq_add_mul ht; rw [h0, zero_mul] at this
    exact h3 (by linear_combination this)
  have hX0 : X ≠ 0 := by
    intro h0; apply hA3ne
    have := hφ; rw [h0] at this; simp only [mX] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination this)
  have hψ : psi3 (lam * a1) (lam ^ 3 * a3) X ≠ 0 := by
    rw [hA1, hA3, psi3_eq, hφ,
      show X ^ 2 * xq al u t + 3 * al ^ 2 * X ^ 2 = X ^ 2 * (xq al u t + 3 * al ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero h3 hX0) (mul_ne_zero (pow_ne_zero 2 hX0) hq)
  have hDRe : 2 * u ^ 3 + 3 * al * (u * t) + (al ^ 3 - 1) = lam ^ 3 * (2 * yR + a1 * xR + a3) := by
    rw [hut]; linear_combination 2 * hu - lam ^ 2 * xR * hA1 - hA3
  have hD : 2 * Y + lam * a1 * X + lam ^ 3 * a3 ≠ 0 :=
    D_ne_zero a1 a3 hl hP (mul_ne_zero (pow_ne_zero 3 hl) hDR) (Mμ := muP al w u t v) (by
      have : muP al w u t v * (2 * Y + 3 * al * X + (al ^ 3 - 1)) =
          (3 * X * X - 3 * al * Y) * (2 * u ^ 3 + 3 * al * (u * t) + (al ^ 3 - 1)) :=
        slope hw ht hv
      rw [hDRe] at this; rw [hA1, hA3]; linear_combination this)
  have e3 := three_nsmul_eq a1 a3 hl hP hR' hD hψ
    (by
      rw [hA1, hA3, npoly_eq, psi3_eq, ntil_of_phi al hφ, hφ]
      linear_combination X ^ 6 * xq_trisect ht +
        9 * X ^ 6 * (xq al u t + 3 * al ^ 2) ^ 2 * hut)
    (by
      rw [hA1, hA3, omega_eq, htil_of_phi al hφ (show ynum al X Y = X ^ 3 * yq al u t from phiY hw ht hv), psi3_eq, hφ]
      linear_combination X ^ 9 * yq_trisect ht + 27 * X ^ 9 * (xq al u t + 3 * al ^ 2) ^ 3 * hu)
  refine ⟨hP, e3.trans (some_eq_some' _ _ _ _ ?_ ?_)⟩
  · exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hl)
  · exact mul_div_cancel_left₀ _ (pow_ne_zero 3 hl)

end Field

end UniformTrisection
end VasiuICM
