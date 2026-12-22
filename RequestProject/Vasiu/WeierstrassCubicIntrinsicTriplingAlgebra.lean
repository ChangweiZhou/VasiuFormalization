import RequestProject.Foundations.TripleFormulaChecks
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.LinearCombination

/-! # Tangent followed by secant over arbitrary commutative rings

These identities reuse the existing kernel-checked G1/G2/G3 certificates.
Only explicit inverses of the two denominators are used. In particular,
there is no field, reducedness, characteristic, or invertibility-of-two
hypothesis.
-/
set_option maxHeartbeats 200000
noncomputable section
namespace VasiuICM.WeierstrassCubic.IntrinsicTriplingAlgebra
open TripleFormula
universe u
variable {A : Type u} [CommRing A]

def denominator (a1 a3 x y : A) : A := 2 * y + a1 * x + a3
def tangentNumerator (a1 x y : A) : A := 3 * x * x - a1 * y
def doubleXNumerator (a1 a3 x y : A) : A :=
  tangentNumerator a1 x y * tangentNumerator a1 x y +
    a1 * tangentNumerator a1 x y * denominator a1 a3 x y -
      2 * x * denominator a1 a3 x y * denominator a1 a3 x y
def doubleYNumerator (a1 a3 x y : A) : A :=
  tangentNumerator a1 x y * psi3 a1 a3 x - y * denominator a1 a3 x y ^ 3 -
    a1 * doubleXNumerator a1 a3 x y * denominator a1 a3 x y -
      a3 * denominator a1 a3 x y ^ 3
def secantNumerator (a1 a3 x y : A) : A :=
  -(doubleYNumerator a1 a3 x y - y * denominator a1 a3 x y ^ 3)

variable (a1 a3 x y di pi : A)
variable (he : y ^ 2 + a1 * x * y + a3 * y = x ^ 3)
variable (hd : denominator a1 a3 x y * di = 1)
variable (hp : psi3 a1 a3 x * pi = 1)

include hd in
private theorem inverse_pow (n : ℕ) :
    denominator a1 a3 x y ^ n * di ^ n = 1 := by
  rw [← mul_pow, hd, one_pow]

include hp in
private theorem psi_inverse_pow (n : ℕ) :
    psi3 a1 a3 x ^ n * pi ^ n = 1 := by
  rw [← mul_pow, hp, one_pow]

include hd in
theorem doubleX_formula :
    doubleXNumerator a1 a3 x y * di ^ 2 =
      (tangentNumerator a1 x y * di) ^ 2 +
        a1 * (tangentNumerator a1 x y * di) - 2 * x := by
  have hd2 := inverse_pow a1 a3 x y di hd 2
  unfold doubleXNumerator
  linear_combination a1 * tangentNumerator a1 x y * di * hd - 2 * x * hd2

include he hd in
theorem doubleX_sub :
    doubleXNumerator a1 a3 x y * di ^ 2 - x = -psi3 a1 a3 x * di ^ 2 := by
  have g1 : doubleXNumerator a1 a3 x y - x * denominator a1 a3 x y *
    denominator a1 a3 x y + psi3 a1 a3 x = 0 := by
    simpa only [doubleXNumerator, tangentNumerator, denominator] using! G1 he
  have hd2 := inverse_pow a1 a3 x y di hd 2
  linear_combination di ^ 2 * g1 + x * hd2

include he hd in
theorem doubleY_formula :
    doubleYNumerator a1 a3 x y * di ^ 3 =
      -(tangentNumerator a1 x y * di *
        (doubleXNumerator a1 a3 x y * di ^ 2 - x) + y) -
          a1 * (doubleXNumerator a1 a3 x y * di ^ 2) - a3 := by
  have g1 : doubleXNumerator a1 a3 x y - x * denominator a1 a3 x y *
    denominator a1 a3 x y + psi3 a1 a3 x = 0 := by
    simpa only [doubleXNumerator, tangentNumerator, denominator] using! G1 he
  have hd2 := inverse_pow a1 a3 x y di hd 2
  have hd3 := inverse_pow a1 a3 x y di hd 3
  unfold doubleYNumerator
  linear_combination tangentNumerator a1 x y * di ^ 3 * g1 +
    tangentNumerator a1 x y * x * di * hd2 - (y + a3) * hd3 -
      a1 * doubleXNumerator a1 a3 x y * di ^ 2 * hd

include he hd hp in
theorem secant_inverse :
    (-denominator a1 a3 x y ^ 2 * pi) *
      (doubleXNumerator a1 a3 x y * di ^ 2 - x) = 1 := by
  rw [doubleX_sub a1 a3 x y di he hd]
  calc
    _ = (denominator a1 a3 x y ^ 2 * di ^ 2) * (psi3 a1 a3 x * pi) := by ring
    _ = 1 := by rw [inverse_pow a1 a3 x y di hd 2, hp, one_mul]

include hd in
theorem secant_slope :
    (doubleYNumerator a1 a3 x y * di ^ 3 - y) *
      (-denominator a1 a3 x y ^ 2 * pi) = secantNumerator a1 a3 x y * di * pi := by
  have hd2 := inverse_pow a1 a3 x y di hd 2
  unfold secantNumerator
  linear_combination -doubleYNumerator a1 a3 x y * di * pi * hd2 +
    -y * denominator a1 a3 x y ^ 2 * pi * hd

include he hd hp in
theorem triplingX_formula :
    (secantNumerator a1 a3 x y * di * pi) ^ 2 +
      a1 * (secantNumerator a1 a3 x y * di * pi) -
        (doubleXNumerator a1 a3 x y * di ^ 2 + x) = npoly a1 a3 x * pi ^ 2 := by
  have g2 : secantNumerator a1 a3 x y * secantNumerator a1 a3 x y +
      a1 * secantNumerator a1 a3 x y * denominator a1 a3 x y * psi3 a1 a3 x -
      (doubleXNumerator a1 a3 x y + x * denominator a1 a3 x y *
        denominator a1 a3 x y) * psi3 a1 a3 x * psi3 a1 a3 x -
      npoly a1 a3 x * denominator a1 a3 x y * denominator a1 a3 x y = 0 := by
    simpa only [secantNumerator, doubleYNumerator, doubleXNumerator, tangentNumerator,
      denominator, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using G2 he
  have hd2 := inverse_pow a1 a3 x y di hd 2
  have hp2 := psi_inverse_pow a1 a3 x pi hp 2
  have hdp : (denominator a1 a3 x y * di) * (psi3 a1 a3 x * pi) = 1 := by
    rw [hd, hp, one_mul]
  have hdp2 : (denominator a1 a3 x y * di) ^ 2 * (psi3 a1 a3 x * pi) ^ 2 = 1 := by
    rw [hd, hp]; ring
  linear_combination di ^ 2 * pi ^ 2 * g2 -
    a1 * secantNumerator a1 a3 x y * di * pi * hdp +
    doubleXNumerator a1 a3 x y * di ^ 2 * hp2 + x * hdp2 +
    npoly a1 a3 x * pi ^ 2 * hd2

include he hd hp in
theorem triplingY_formula :
    -(secantNumerator a1 a3 x y * di * pi *
      (npoly a1 a3 x * pi ^ 2 - doubleXNumerator a1 a3 x y * di ^ 2) +
        doubleYNumerator a1 a3 x y * di ^ 3) -
      a1 * (npoly a1 a3 x * pi ^ 2) - a3 = omegaPoly a1 a3 x y * pi ^ 3 := by
  have g3 : secantNumerator a1 a3 x y *
      (npoly a1 a3 x * denominator a1 a3 x y * denominator a1 a3 x y -
        doubleXNumerator a1 a3 x y * psi3 a1 a3 x * psi3 a1 a3 x) +
      doubleYNumerator a1 a3 x y * psi3 a1 a3 x ^ 3 +
      a1 * npoly a1 a3 x * denominator a1 a3 x y ^ 3 * psi3 a1 a3 x +
      a3 * denominator a1 a3 x y ^ 3 * psi3 a1 a3 x ^ 3 +
      omegaPoly a1 a3 x y * denominator a1 a3 x y ^ 3 = 0 := by
    simpa only [secantNumerator, doubleYNumerator, doubleXNumerator, tangentNumerator,
      denominator, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using G3 he
  have hd2 := inverse_pow a1 a3 x y di hd 2
  have hd3 := inverse_pow a1 a3 x y di hd 3
  have hp2 := psi_inverse_pow a1 a3 x pi hp 2
  have hp3 := psi_inverse_pow a1 a3 x pi hp 3
  have hd3p : (denominator a1 a3 x y * di) ^ 3 * (psi3 a1 a3 x * pi) = 1 := by
    rw [hd, hp]; ring
  have hdp3 : (denominator a1 a3 x y * di) ^ 3 * (psi3 a1 a3 x * pi) ^ 3 = 1 := by
    rw [hd, hp]; ring
  linear_combination -di ^ 3 * pi ^ 3 * g3 +
    secantNumerator a1 a3 x y * npoly a1 a3 x * di * pi ^ 3 * hd2 -
    secantNumerator a1 a3 x y * doubleXNumerator a1 a3 x y * di ^ 3 * pi * hp2 +
    doubleYNumerator a1 a3 x y * di ^ 3 * hp3 +
    a1 * npoly a1 a3 x * pi ^ 2 * hd3p + a3 * hdp3 +
    omegaPoly a1 a3 x y * pi ^ 3 * hd3

end VasiuICM.WeierstrassCubic.IntrinsicTriplingAlgebra
