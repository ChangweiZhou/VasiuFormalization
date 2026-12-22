import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra
import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-! # An addition formula near an infinite first input

The first input is the actual Y-chart point `[u:1:v]` and the second is
the actual affine point `[x:y:1]`. A new denominator E is identically one
on the zero section u = v = 0. On D(E), the output is in the affine Z chart.
The equation proof uses polynomial identities and no cancellation. The
coverage statement D(v) union D(E) = Spec R needs no ellipticity assumption.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

namespace InputInfinityAlgebra

variable {R : Type*} [CommRing R]

def difference (u v x : R) : R := u - x * v

def vertical (v y : R) : R := 1 - y * v

def linearCoefficient (W : WeierstrassCurve R) (x y d q : R) : R :=
  (2 * y + W.a₁ * x + W.a₃) * q -
    (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) * d

def quadraticCoefficient (W : WeierstrassCurve R) (x d q : R) : R :=
  q ^ 2 + W.a₁ * d * q - (3 * x + W.a₂) * d ^ 2

def denominator (W : WeierstrassCurve R) (u v x y : R) : R :=
  quadraticCoefficient W x (difference u v x) (vertical v y) +
    v * linearCoefficient W x y (difference u v x) (vertical v y)

def coordinates (W : WeierstrassCurve R) (u v x y : R) : Fin 3 → R :=
  let d := difference u v x
  let q := vertical v y
  let c := linearCoefficient W x y d q
  let e := denominator W u v x y
  let X := x * e - d * c
  ![X, -(y * e - q * c) - W.a₁ * X - W.a₃ * e, e]

private def homogeneousExpression (W : WeierstrassCurve R) (X Y Z : R) : R :=
  Y ^ 2 * Z + W.a₁ * X * Y * Z + W.a₃ * Y * Z ^ 2 -
    (X ^ 3 + W.a₂ * X ^ 2 * Z + W.a₄ * X * Z ^ 2 + W.a₆ * Z ^ 3)

private theorem lineExpression (W : WeierstrassCurve R) (x y d q t s : R) :
    homogeneousExpression W (x * s + d * t) (y * s + q * t) s =
      s ^ 3 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) +
      t * s ^ 2 * linearCoefficient W x y d q +
      t ^ 2 * s * quadraticCoefficient W x d q - t ^ 3 * d ^ 3 := by
  dsimp only [homogeneousExpression, linearCoefficient, quadraticCoefficient]
  ring

private theorem homogeneousExpression_neg (W : WeierstrassCurve R) (X Y Z : R) :
    homogeneousExpression W X (-Y - W.a₁ * X - W.a₃ * Z) Z =
      homogeneousExpression W X Y Z := by
  dsimp only [homogeneousExpression]
  ring

/-- The identity that replaces division by the first input's Z coordinate. -/
theorem denominator_identity (W : WeierstrassCurve R) (u v x y : R)
    (hP : W.toProjective.Equation ![u, 1, v]) (hQ : W.toAffine.Equation x y) :
    v * denominator W u v x y = difference u v x ^ 3 := by
  have hP' := (WeierstrassCurve.Projective.equation_iff _).mp hP
  have hQ' := (WeierstrassCurve.Affine.equation_iff' x y).mp hQ
  simp only [WeierstrassCurve.Projective.fin3_def_ext, one_pow, one_mul, mul_one] at hP'
  dsimp only [denominator, linearCoefficient, quadraticCoefficient, difference, vertical]
  linear_combination hP' - v ^ 3 * hQ'

/-- The new triple lies on the homogeneous cubic, even when E is not a unit. -/
theorem coordinates_equation (W : WeierstrassCurve R) (u v x y : R)
    (hP : W.toProjective.Equation ![u, 1, v]) (hQ : W.toAffine.Equation x y) :
    W.toProjective.Equation (coordinates W u v x y) := by
  let d := difference u v x
  let q := vertical v y
  let c := linearCoefficient W x y d q
  let b := quadraticCoefficient W x d q
  let e := denominator W u v x y
  have he : e = b + v * c := rfl
  have hd : v * e = d ^ 3 := denominator_identity W u v x y hP hQ
  have hQ' := (WeierstrassCurve.Affine.equation_iff' x y).mp hQ
  have hthird : homogeneousExpression W (x * e + d * (-c))
      (y * e + q * (-c)) e = 0 := by
    rw [lineExpression, hQ', mul_zero, zero_add]
    change (-c) * e ^ 2 * c + (-c) ^ 2 * e * b - (-c) ^ 3 * d ^ 3 = 0
    linear_combination -c ^ 3 * hd - c ^ 2 * e * he
  have hthird' : homogeneousExpression W (x * e - d * c)
      (y * e - q * c) e = 0 := by
    simpa only [mul_neg, ← sub_eq_add_neg] using! hthird
  rw [WeierstrassCurve.Projective.equation_iff]
  change homogeneousExpression W (x * e - d * c)
    (-(y * e - q * c) - W.a₁ * (x * e - d * c) - W.a₃ * e) e = 0
  rw [homogeneousExpression_neg]
  exact hthird'

@[simp] theorem denominator_zero (W : WeierstrassCurve R) (x y : R) :
    denominator W 0 0 x y = 1 := by
  simp [denominator, difference, vertical, quadraticCoefficient, linearCoefficient]

@[simp] theorem coordinates_zero (W : WeierstrassCurve R) (x y : R) :
    coordinates W 0 0 x y = ![x, y, 1] := by
  ext i
  fin_cases i <;>
    simp [coordinates, denominator, difference, vertical,
      quadraticCoefficient, linearCoefficient] <;> ring

/-- Polynomial specialization at the zero first input, for an arbitrary
ring homomorphism. Normalization stays in abstract rings. -/
theorem denominator_map_zero {K : Type*} [CommRing K]
    (W : WeierstrassCurve R) (u v x y : R) (f : R →+* K)
    (hu : f u = 0) (hv : f v = 0) :
    f (denominator W u v x y) = 1 := by
  simp [denominator, difference, vertical, linearCoefficient, quadraticCoefficient,
    RingHom.map_add (α := R) (β := K) f,
    RingHom.map_mul (α := R) (β := K) f,
    RingHom.map_sub (α := R) (β := K) f,
    RingHom.map_pow (α := R) (β := K) f, hu, hv]

theorem coordinates_map_zero {K : Type*} [CommRing K]
    (W : WeierstrassCurve R) (u v x y : R) (f : R →+* K)
    (hu : f u = 0) (hv : f v = 0) :
    (fun i => f (coordinates W u v x y i)) = ![f x, f y, 1] := by
  ext i
  fin_cases i <;>
    simp [coordinates, denominator, difference, vertical,
      linearCoefficient, quadraticCoefficient,
      RingHom.map_add (α := R) (β := K) f,
      RingHom.map_mul (α := R) (β := K) f,
      RingHom.map_sub (α := R) (β := K) f,
      RingHom.map_neg (α := R) (β := K) f,
      RingHom.map_pow (α := R) (β := K) f, map_ofNat, hu, hv] <;> ring

/-- Over a field, the denominator is one whenever the first input has Z = 0.
The original coefficient ring in the later application need not be a field. -/
theorem denominator_map_eq_one_of_v_eq_zero
    {K : Type*} [Field K] (W : WeierstrassCurve R) (u v x y : R)
    (hP : W.toProjective.Equation ![u, 1, v])
    (f : R →+* K) (hv : f v = 0) : f (denominator W u v x y) = 1 := by
  have hP' := (WeierstrassCurve.Projective.equation_iff _).mp hP
  simp only [WeierstrassCurve.Projective.fin3_def_ext, one_pow, one_mul, mul_one] at hP'
  have hf := congrArg f hP'
  have hu : f u = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    apply neg_eq_zero.mp
    simpa only [map_sub, map_add, map_mul, map_pow, map_zero, hv,
      mul_zero, zero_mul, zero_add, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_sub] using hf
  simp [denominator, quadraticCoefficient, linearCoefficient, difference, vertical,
    map_sub, map_add, map_mul, map_pow, hv, hu]

/-- On the Y×Z input chart, the old affine-input locus D(v) and this new
addition chart D(E) cover. This statement uses only the first curve equation. -/
theorem generators_span_eq_top (W : WeierstrassCurve R) (u v x y : R)
    (hP : W.toProjective.Equation ![u, 1, v]) :
    Ideal.span ({v, denominator W u v x y} : Set R) = ⊤ := by
  by_contra hproper
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  have hv : Ideal.Quotient.mk M v = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have he : Ideal.Quotient.mk M (denominator W u v x y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hone := denominator_map_eq_one_of_v_eq_zero W u v x y hP
    (Ideal.Quotient.mk M) hv
  exact one_ne_zero (hone.symm.trans he)

end InputInfinityAlgebra

end VasiuICM.WeierstrassCubic
