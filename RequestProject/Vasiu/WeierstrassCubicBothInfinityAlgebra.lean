import RequestProject.Vasiu.WeierstrassCubicInputInfinityAlgebra

/-! # A divided-difference addition formula near two infinite inputs

The two input points use the actual Y chart. The line slope is supplied by
an explicit divided difference whose denominator is one at the origin.
No cancellation by the difference of the two input coordinates is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.BothInfinityAlgebra
variable {R : Type*} [CommRing R]

def equation (W : WeierstrassCurve R) (u v : R) : R :=
  v + W.a₁*u*v + W.a₃*v^2 - (u^3 + W.a₂*u^2*v + W.a₄*u*v^2 + W.a₆*v^3)

def differenceDenominator (W : WeierstrassCurve R) (u v t : R) : R :=
  1 + W.a₁*u + W.a₃*(v+t) - W.a₂*u^2 - W.a₄*u*(v+t) - W.a₆*(v^2+v*t+t^2)

def differenceNumerator (W : WeierstrassCurve R) (u s t : R) : R :=
  u^2+u*s+s^2 - W.a₁*t + W.a₂*(u+s)*t + W.a₄*t^2

def leadingDenominator (W : WeierstrassCurve R) (l : R) : R :=
  1 + W.a₂*l + W.a₄*l^2 + W.a₆*l^3

def quadraticCoefficient (W : WeierstrassCurve R) (l m : R) : R :=
  W.a₁*l + W.a₃*l^2 - W.a₂*m - 2*W.a₄*l*m - 3*W.a₆*l^2*m

def linearCoefficient (W : WeierstrassCurve R) (l m : R) : R :=
  l + W.a₁*m + 2*W.a₃*l*m - W.a₄*m^2 - 3*W.a₆*l*m^2

def constantCoefficient (W : WeierstrassCurve R) (m : R) : R :=
  m + W.a₃*m^2 - W.a₆*m^3

def coordinates (W : WeierstrassCurve R) (u v s t i j : R) : Fin 3 → R :=
  let l := differenceNumerator W u s t*i
  let m := t-l*s
  let r := quadraticCoefficient W l m*j-u-s
  let z := l*r+m
  ![r,-1-W.a₁*r-W.a₃*z,z]

theorem difference_identity (W : WeierstrassCurve R) (u v s t : R) :
    equation W u v - equation W s t =
      (v-t)*differenceDenominator W u v t - (u-s)*differenceNumerator W u s t := by
  dsimp only [equation, differenceDenominator, differenceNumerator]
  ring

theorem equation_line (W : WeierstrassCurve R) (l m r : R) :
    equation W r (l*r+m) =
      -leadingDenominator W l*r^3 + quadraticCoefficient W l m*r^2 +
        linearCoefficient W l m*r + constantCoefficient W m := by
  dsimp only [equation, leadingDenominator, quadraticCoefficient,
    linearCoefficient, constantCoefficient]
  ring

theorem line_divided_difference (W : WeierstrassCurve R) (l m u s : R) :
    -leadingDenominator W l*(u^2+u*s+s^2) + quadraticCoefficient W l m*(u+s) +
        linearCoefficient W l m =
      l*differenceDenominator W u (l*u+m) (l*s+m) -
        differenceNumerator W u s (l*s+m) := by
  dsimp only [leadingDenominator, quadraticCoefficient, linearCoefficient,
    differenceDenominator, differenceNumerator]
  ring

private theorem cubic_remainder (a b c e u s r : R) :
    a*r^3+b*r^2+c*r+e =
      (a*u^3+b*u^2+c*u+e) + (r-u)*(a*(u^2+u*s+s^2)+b*(u+s)+c) +
        (r-u)*(r-s)*(a*(r+u+s)+b) := by ring

/-- The explicit slope remains valid on the diagonal of the two inputs. -/
theorem line_through_inputs (W : WeierstrassCurve R) (u v s t i : R)
    (hP : equation W u v = 0) (hQ : equation W s t = 0)
    (hi : differenceDenominator W u v t*i = 1) :
    let l := differenceNumerator W u s t*i
    let m := t-l*s
    v = l*u+m := by
  have hd := difference_identity W u v s t
  rw [hP,hQ,sub_self] at hd
  have hd' : (v-t)*differenceDenominator W u v t =
      (u-s)*differenceNumerator W u s t := sub_eq_zero.mp hd.symm
  have hm := congrArg (fun x : R => x*i) hd'
  dsimp only
  linear_combination hm - (v-t)*hi

/-- The third line intersection satisfies the original Y equation.
The two named denominator inverses are the only additional data. -/
theorem third_equation (W : WeierstrassCurve R) (u v s t i j : R)
    (hP : equation W u v = 0) (hQ : equation W s t = 0)
    (hi : differenceDenominator W u v t*i = 1)
    (hj : leadingDenominator W (differenceNumerator W u s t*i)*j = 1) :
    let l := differenceNumerator W u s t*i
    let m := t-l*s
    let r := quadraticCoefficient W l m*j-u-s
    equation W r (l*r+m) = 0 := by
  let l := differenceNumerator W u s t*i
  let m := t-l*s
  let r := quadraticCoefficient W l m*j-u-s
  have hv : v = l*u+m := line_through_inputs W u v s t i hP hQ hi
  have ht : t = l*s+m := by dsimp only [m]; ring
  have hline : l*differenceDenominator W u v t-differenceNumerator W u s t = 0 := by
    dsimp only [l]
    linear_combination differenceNumerator W u s t*hi
  have hdiv : -leadingDenominator W l*(u^2+u*s+s^2) +
      quadraticCoefficient W l m*(u+s)+linearCoefficient W l m = 0 := by
    rw [line_divided_difference, ← hv, ← ht]
    exact hline
  have hroot : -leadingDenominator W l*(r+u+s)+quadraticCoefficient W l m = 0 := by
    dsimp only [r]
    linear_combination -quadraticCoefficient W l m*hj
  change equation W r (l*r+m) = 0
  rw [equation_line, cubic_remainder]
  rw [← equation_line, ← hv, hP, hdiv, hroot]
  ring

private theorem equation_neg (W : WeierstrassCurve R) (r z : R)
    (h : equation W r z = 0) :
    W.toProjective.Equation ![r,-1-W.a₁*r-W.a₃*z,z] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp only [WeierstrassCurve.Projective.fin3_def_ext]
  dsimp only [equation] at h
  linear_combination h

/-- Negating the third intersection gives the homogeneous sum triple. -/
theorem coordinates_equation (W : WeierstrassCurve R) (u v s t i j : R)
    (hP : W.toProjective.Equation ![u,1,v])
    (hQ : W.toProjective.Equation ![s,1,t])
    (hi : differenceDenominator W u v t*i = 1)
    (hj : leadingDenominator W (differenceNumerator W u s t*i)*j = 1) :
    W.toProjective.Equation (coordinates W u v s t i j) := by
  have hp : equation W u v = 0 := by
    simpa only [equation, WeierstrassCurve.Projective.fin3_def_ext,
      one_pow, one_mul, mul_one] using (WeierstrassCurve.Projective.equation_iff _).mp hP
  have hq : equation W s t = 0 := by
    simpa only [equation, WeierstrassCurve.Projective.fin3_def_ext,
      one_pow, one_mul, mul_one] using (WeierstrassCurve.Projective.equation_iff _).mp hQ
  have h := third_equation W u v s t i j hp hq hi hj
  exact equation_neg W _ _ h

@[simp] theorem differenceDenominator_zero (W : WeierstrassCurve R) :
    differenceDenominator W 0 0 0 = 1 := by simp [differenceDenominator]

@[simp] theorem differenceNumerator_zero (W : WeierstrassCurve R) :
    differenceNumerator W 0 0 0 = 0 := by simp [differenceNumerator]

@[simp] theorem leadingDenominator_zero (W : WeierstrassCurve R) :
    leadingDenominator W 0 = 1 := by simp [leadingDenominator]

@[simp] theorem coordinates_zero (W : WeierstrassCurve R) :
    coordinates W 0 0 0 0 1 1 = ![0,-1,0] := by
  ext i
  fin_cases i <;> simp [coordinates, differenceNumerator, quadraticCoefficient]

end VasiuICM.WeierstrassCubic.BothInfinityAlgebra
