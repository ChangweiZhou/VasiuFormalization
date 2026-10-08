import RequestProject.Vasiu.WeierstrassCubicInputInfinityAlgebra

/-! On the overlap, v, E and d are all units. These identities compare the
normalized new output with the existing affine secant formulas using only
specified inverses. The next scheme-level step is to specialize them through
the two actual localization maps on D(vE).
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic.InputInfinityAlgebra

variable {R : Type*} [CommRing R]

theorem denominator_map {K : Type*} [CommRing K]
    (W : WeierstrassCurve R) (u v x y : R) (f : R →+* K) :
    f (denominator W u v x y) = denominator (W.map f) (f u) (f v) (f x) (f y) := by
  simp [denominator, difference, vertical, linearCoefficient, quadraticCoefficient,
    WeierstrassCurve.map, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem coordinates_map {K : Type*} [CommRing K]
    (W : WeierstrassCurve R) (u v x y : R) (f : R →+* K) (i : Fin 3) :
    f (coordinates W u v x y i) = coordinates (W.map f) (f u) (f v) (f x) (f y) i := by
  fin_cases i <;>
    simp [coordinates, denominator, difference, vertical, linearCoefficient,
      quadraticCoefficient, WeierstrassCurve.map,
      map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]

theorem inverse_difference (v e d iv ie : R)
    (hv : v * iv = 1) (he : e * ie = 1) (hrel : v * e = d ^ 3) :
    d * (d ^ 2 * iv * ie) = 1 := by
  calc
    _ = d ^ 3 * iv * ie := by ring
    _ = (v * iv) * (e * ie) := by rw [← hrel]; ring
    _ = 1 := by rw [hv, he, one_mul]

theorem inverse_affine_difference (u v x iv id : R)
    (hv : v * iv = 1) (hd : difference u v x * id = 1) :
    (u * iv - x) * (v * id) = 1 := by
  dsimp only [difference] at hd
  linear_combination hd + u * id * hv

theorem slope_normalize (v y iv id : R) (hv : v * iv = 1) :
    (iv - y) * (v * id) = vertical v y * id := by
  dsimp only [vertical]
  linear_combination id * hv

theorem inverse_unique (a b c : R) (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  calc
    b = b * (a * c) := by rw [hc, mul_one]
    _ = (a * b) * c := by ring
    _ = c := by rw [hb, one_mul]

theorem affine_of_yChart (W : WeierstrassCurve R) (u v iv : R)
    (hP : W.toProjective.Equation ![u, 1, v]) (hv : v * iv = 1) :
    W.toAffine.Equation (u * iv) iv := by
  have hi : IsUnit iv := isUnit_iff_exists_inv.mpr ⟨v, (mul_comm iv v).trans hv⟩
  have hs := (WeierstrassCurve.Projective.equation_smul ![u, 1, v] hi).mpr hP
  have hscale : iv • ![u, 1, v] = ![u * iv, iv, 1] := by
    ext i
    fin_cases i <;>
      simp [WeierstrassCurve.Projective.smul_fin3,
        WeierstrassCurve.Projective.fin3_def_ext, mul_comm, hv]
  rw [hscale] at hs
  exact (WeierstrassCurve.Projective.equation_some _ _).mp hs

theorem normalize_secant_x (W : WeierstrassCurve R)
    (u v x y iv id ie : R)
    (hv : v * iv = 1) (hd : difference u v x * id = 1)
    (he : denominator W u v x y * ie = 1)
    (hrel : v * denominator W u v x y = difference u v x ^ 3) :
    coordinates W u v x y 0 * ie =
      W.toAffine.addX (u * iv) x (vertical v y * id) := by
  let d := difference u v x
  let q := vertical v y
  let c := linearCoefficient W x y d q
  let b := quadraticCoefficient W x d q
  let e := denominator W u v x y
  have hdef : e = b + v * c := rfl
  have hei : e * ie = 1 := he
  have hdi : d * id = 1 := hd
  have hve : v * e = d ^ 3 := hrel
  have hX : coordinates W u v x y 0 * ie = x - d * c * ie := by
    change (x * e - d * c) * ie = _
    linear_combination x * hei
  have hdiv : d ^ 3 * ie = v := by
    rw [← hve, mul_assoc, hei, mul_one]
  have hev : e = d ^ 3 * iv := by
    rw [← hve]
    linear_combination -e * hv
  have hdu : d * iv = u * iv - x := by
    dsimp only [d, difference]
    linear_combination -x * hv
  have hnew : (x - d * c * ie) * d ^ 2 = x * d ^ 2 - v * c := by
    calc
      _ = x * d ^ 2 - c * (d ^ 3 * ie) := by ring
      _ = _ := by rw [hdiv]; ring
  have hold : W.toAffine.addX (u * iv) x (q * id) * d ^ 2 =
      q ^ 2 + W.a₁ * q * d - (W.a₂ + u * iv + x) * d ^ 2 := by
    change ((q * id) ^ 2 + W.a₁ * (q * id) - W.a₂ - u * iv - x) * d ^ 2 = _
    calc
      _ = q ^ 2 * (d * id) ^ 2 + W.a₁ * q * d * (d * id) -
          (W.a₂ + u * iv + x) * d ^ 2 := by ring
      _ = _ := by rw [hdi]; ring
  have hprod : (x - d * c * ie) * d ^ 2 =
      W.toAffine.addX (u * iv) x (q * id) * d ^ 2 := by
    rw [hnew, hold]
    have hvc : v * c = e - b := by linear_combination -hdef
    rw [hvc, hev]
    change x * d ^ 2 - (d ^ 3 * iv -
      (q ^ 2 + W.a₁ * d * q - (3 * x + W.a₂) * d ^ 2)) = _
    linear_combination -d ^ 2 * hdu
  rw [hX]
  calc
    x - d * c * ie = ((x - d * c * ie) * d ^ 2) * id ^ 2 := by
      simp only [mul_assoc, ← mul_pow, hdi, one_pow, mul_one]
    _ = (W.toAffine.addX (u * iv) x (q * id) * d ^ 2) * id ^ 2 := by rw [hprod]
    _ = W.toAffine.addX (u * iv) x (q * id) := by
      simp only [mul_assoc, ← mul_pow, hdi, one_pow, mul_one]

theorem normalize_secant_y (W : WeierstrassCurve R)
    (u v x y iv id ie : R)
    (hv : v * iv = 1) (hd : difference u v x * id = 1)
    (he : denominator W u v x y * ie = 1)
    (hrel : v * denominator W u v x y = difference u v x ^ 3) :
    coordinates W u v x y 1 * ie =
      W.toAffine.addY (u * iv) x iv (vertical v y * id) := by
  let d := difference u v x
  let q := vertical v y
  let c := linearCoefficient W x y d q
  let e := denominator W u v x y
  have hei : e * ie = 1 := he
  have hdi : d * id = 1 := hd
  have hdu : d * iv = u * iv - x := by
    dsimp only [d, difference]
    linear_combination -x * hv
  have hqv : iv - q * iv = y := by
    dsimp only [q, vertical]
    linear_combination y * hv
  have hx : W.toAffine.addX (u * iv) x (q * id) = x - d * c * ie := by
    rw [← normalize_secant_x W u v x y iv id ie hv hd he hrel]
    change (x * e - d * c) * ie = _
    linear_combination x * hei
  have hline : (q * id) * (W.toAffine.addX (u * iv) x (q * id) - u * iv) + iv =
      y - q * c * ie := by
    have hxshift : x - d * c * ie - u * iv = -d * iv - d * c * ie := by
      linear_combination hdu
    rw [hx, hxshift]
    calc
      _ = -(q * (d * id)) * iv - q * (d * id) * c * ie + iv := by ring
      _ = _ := by rw [hdi]; linear_combination hqv
  change (-(y * e - q * c) - W.a₁ * (x * e - d * c) - W.a₃ * e) * ie =
    -((q * id) * (W.toAffine.addX (u * iv) x (q * id) - u * iv) + iv) -
      W.a₁ * W.toAffine.addX (u * iv) x (q * id) - W.a₃
  rw [hline, hx]
  linear_combination (-y - W.a₁ * x - W.a₃) * hei

end VasiuICM.WeierstrassCubic.InputInfinityAlgebra
