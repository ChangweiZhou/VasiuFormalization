import RequestProject.Vasiu.WeierstrassCubicBothInfinityAlgebra
import RequestProject.Vasiu.WeierstrassCubicInputInfinitySecantAlgebra

/-! # Polynomial comparison of the two-infinity addition formula

The binary cubic on the checked line factors with its three actual roots.
Coefficient identities compare both the mixed-input formula and the cleared
affine formula without cancelling either input-coordinate difference.
All calculations take place in an abstract commutative ring.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
open BothInfinityAlgebra
variable {R : Type*} [CommRing R]

/-- Coefficients of the actual binary cubic on a line through the two inputs.
The canonical constructor below proves these facts from the two curve equations
and the two denominator inverses used by the actual neighborhood. -/
structure LineData (W : WeierstrassCurve R) (u v s t l m r z : R) : Prop where
  first : v = l*u+m
  second : t = l*s+m
  third : z = l*r+m
  quadratic : quadraticCoefficient W l m = leadingDenominator W l*(u+s+r)
  linear : linearCoefficient W l m = -leadingDenominator W l*(u*s+u*r+s*r)
  constant : constantCoefficient W m = leadingDenominator W l*u*s*r

theorem canonicalLineData (W : WeierstrassCurve R) (u v s t i j : R)
    (hP : W.toProjective.Equation ![u,1,v]) (hQ : W.toProjective.Equation ![s,1,t])
    (hi : differenceDenominator W u v t*i = 1)
    (hj : leadingDenominator W (differenceNumerator W u s t*i)*j = 1) :
    let l := differenceNumerator W u s t*i
    let m := t-l*s
    let r := quadraticCoefficient W l m*j-u-s
    LineData W u v s t l m r (l*r+m) := by
  let l := differenceNumerator W u s t*i
  let m := t-l*s
  let r := quadraticCoefficient W l m*j-u-s
  have hp : equation W u v = 0 := by
    simpa only [equation, WeierstrassCurve.Projective.fin3_def_ext,
      one_pow, one_mul, mul_one] using (WeierstrassCurve.Projective.equation_iff _).mp hP
  have hq : equation W s t = 0 := by
    simpa only [equation, WeierstrassCurve.Projective.fin3_def_ext,
      one_pow, one_mul, mul_one] using (WeierstrassCurve.Projective.equation_iff _).mp hQ
  have hv : v = l*u+m := line_through_inputs W u v s t i hp hq hi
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
  have hquad : quadraticCoefficient W l m = leadingDenominator W l*(u+s+r) := by
    linear_combination hroot
  have hlin : linearCoefficient W l m = -leadingDenominator W l*(u*s+u*r+s*r) := by
    linear_combination hdiv-(u+s)*hroot
  have hpoly : -leadingDenominator W l*u^3+quadraticCoefficient W l m*u^2+
      linearCoefficient W l m*u+constantCoefficient W m = 0 := by
    rw [← equation_line, ← hv]
    exact hp
  have hconst : constantCoefficient W m = leadingDenominator W l*u*s*r := by
    rw [hquad, hlin] at hpoly
    linear_combination hpoly
  exact ⟨hv, ht, rfl, hquad, hlin, hconst⟩

def homogeneous (W : WeierstrassCurve R) (X Y Z : R) : R :=
  Y^2*Z+W.a₁*X*Y*Z+W.a₃*Y*Z^2-
    (X^3+W.a₂*X^2*Z+W.a₄*X*Z^2+W.a₆*Z^3)

private theorem homogeneous_line (W : WeierstrassCurve R) (l m X Y : R) :
    homogeneous W X Y (l*X+m*Y) = -leadingDenominator W l*X^3+
      quadraticCoefficient W l m*X^2*Y+linearCoefficient W l m*X*Y^2+
        constantCoefficient W m*Y^3 := by
  dsimp only [homogeneous, leadingDenominator, quadraticCoefficient,
    linearCoefficient, constantCoefficient]
  ring

/-- Actual binary factorization, including the diagonal and nonreduced rings. -/
theorem binary_factorization (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) (X Y : R) :
    homogeneous W X Y (l*X+m*Y) =
      -leadingDenominator W l*(X-u*Y)*(X-s*Y)*(X-r*Y) := by
  rw [homogeneous_line, h.quadratic, h.linear, h.constant]
  ring

def infinityQuadratic (W : WeierstrassCurve R) (l m : R) : R :=
  l^2-W.a₁*l*m-W.a₂*m^2

private theorem infinity_derivativeY (W : WeierstrassCurve R) (l m : R) :
    m*infinityQuadratic W l m = quadraticCoefficient W l m*m^2-
      2*linearCoefficient W l m*m*l+3*constantCoefficient W m*l^2 := by
  dsimp only [infinityQuadratic, quadraticCoefficient, linearCoefficient, constantCoefficient]
  ring

private theorem infinity_derivativeX (W : WeierstrassCurve R) (l m : R) :
    -3*m^2+l*infinityQuadratic W l m = -3*leadingDenominator W l*m^2-
      2*quadraticCoefficient W l m*m*l+linearCoefficient W l m*l^2 := by
  dsimp only [infinityQuadratic, leadingDenominator, quadraticCoefficient, linearCoefficient]
  ring

private theorem homogeneous_infinity (W : WeierstrassCurve R) (l m : R) :
    homogeneous W m (-l) (l*m+m*(-l)) = -m^3 := by
  dsimp only [homogeneous]
  ring

theorem infinity_cube (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) :
    m^3 = leadingDenominator W l*v*t*z := by
  have hf := binary_factorization W u v s t l m r z h m (-l)
  rw [homogeneous_infinity] at hf
  rw [h.first, h.second, h.third]
  linear_combination -hf

theorem infinity_firstCoefficient (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) :
    m*infinityQuadratic W l m = leadingDenominator W l*(u*t*z+s*v*z+r*v*t) := by
  rw [infinity_derivativeY, h.quadratic, h.linear, h.constant,
    h.first, h.second, h.third]
  ring

theorem infinity_secondCoefficient (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) :
    -3*m^2+l*infinityQuadratic W l m = -leadingDenominator W l*(t*z+v*z+v*t) := by
  rw [infinity_derivativeX, h.quadratic, h.linear, h.first, h.second, h.third]
  ring

/-- The line derivative at the second input, before affine normalization. -/
theorem second_input_derivative (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) :
    m*(W.a₁*t-3*s^2-2*W.a₂*s*t-W.a₄*t^2)-
      l*(2*t+W.a₁*s*t+W.a₃*t^2) = leadingDenominator W l*(u-s)*t*(s-r) := by
  have hd : m*(W.a₁*t-3*s^2-2*W.a₂*s*t-W.a₄*t^2)-
      l*(2*t+W.a₁*s*t+W.a₃*t^2) =
      m*(-3*leadingDenominator W l*s^2+2*quadraticCoefficient W l m*s+
        linearCoefficient W l m)-
      l*(quadraticCoefficient W l m*s^2+2*linearCoefficient W l m*s+
        3*constantCoefficient W m) := by
    rw [h.second]
    dsimp only [leadingDenominator, quadraticCoefficient, linearCoefficient, constantCoefficient]
    ring
  rw [hd, h.quadratic, h.linear, h.constant, h.second]
  ring

/-- The quadratic line coefficient at the second input. -/
theorem second_input_quadratic (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) :
    t*infinityQuadratic W l m-3*s*m^2 =
      leadingDenominator W l*t*((u-s)*z-v*(s-r)) := by
  have hm := infinity_firstCoefficient W u v s t l m r z h
  have hl := infinity_secondCoefficient W u v s t l m r z h
  linear_combination hm+s*hl+infinityQuadratic W l m*h.second

private theorem normalized_linearCoefficient (W : WeierstrassCurve R)
    (s t l m delta it : R) (ht : t*it = 1) :
    InputInfinityAlgebra.linearCoefficient W (s*it) it (m*delta) (-l*delta) =
      delta*it^2*(m*(W.a₁*t-3*s^2-2*W.a₂*s*t-W.a₄*t^2)-
        l*(2*t+W.a₁*s*t+W.a₃*t^2)) := by
  dsimp only [InputInfinityAlgebra.linearCoefficient]
  linear_combination
    delta*(W.a₃*l*(t*it+1)+W.a₄*m*(t*it+1)+
      (2*l+W.a₁*l*s-W.a₁*m+2*W.a₂*m*s)*it)*ht

/-- The mixed-input chord direction is (m,-l) times the actual divided difference. -/
theorem mixed_direction (u v s t l m it : R)
    (hv : v = l*u+m) (ht : t = l*s+m) (hti : t*it = 1) :
    InputInfinityAlgebra.difference u v (s*it) = m*((u-s)*it) ∧
      InputInfinityAlgebra.vertical v it = -l*((u-s)*it) := by
  constructor
  · dsimp only [InputInfinityAlgebra.difference]
    linear_combination -u*hti+u*it*ht-s*it*hv
  · dsimp only [InputInfinityAlgebra.vertical]
    linear_combination -hti+it*ht-it*hv

/-- The proposed mixed linear coefficient is proved, not assumed. -/
theorem mixed_linearCoefficient (W : WeierstrassCurve R) (u v s t l m r z it : R)
    (h : LineData W u v s t l m r z) (hti : t*it = 1) :
    InputInfinityAlgebra.linearCoefficient W (s*it) it
      (InputInfinityAlgebra.difference u v (s*it)) (InputInfinityAlgebra.vertical v it) =
      leadingDenominator W l*((u-s)*it)^2*(s-r) := by
  obtain ⟨hd,hq⟩ := mixed_direction u v s t l m it h.first h.second hti
  rw [hd, hq, normalized_linearCoefficient _ _ _ _ _ _ _ hti,
    second_input_derivative W u v s t l m r z h]
  linear_combination leadingDenominator W l*(u-s)^2*it^2*(s-r)*hti

/-- The proposed mixed denominator follows from binary coefficient comparison. -/
theorem mixed_denominator (W : WeierstrassCurve R) (u v s t l m r z it : R)
    (h : LineData W u v s t l m r z) (hti : t*it = 1) :
    InputInfinityAlgebra.denominator W u v (s*it) it =
      leadingDenominator W l*((u-s)*it)^2*(u-s)*z := by
  have hc := mixed_linearCoefficient W u v s t l m r z it h hti
  have hb := second_input_quadratic W u v s t l m r z h
  obtain ⟨hd,hq⟩ := mixed_direction u v s t l m it h.first h.second hti
  dsimp only [InputInfinityAlgebra.denominator]
  rw [hc, hd, hq]
  dsimp only [InputInfinityAlgebra.quadraticCoefficient, infinityQuadratic] at hb ⊢
  linear_combination ((u-s)*it)^2*it*hb-
    ((u-s)*it)^2*(l^2-W.a₁*l*m-W.a₂*m^2-
      leadingDenominator W l*((u-s)*z-v*(s-r)))*hti

/-- The key relation has no cancellation by u-s. -/
theorem mixed_cross_relation (W : WeierstrassCurve R) (u v s t l m r z it : R)
    (h : LineData W u v s t l m r z) (hti : t*it = 1) :
    (s-r)*InputInfinityAlgebra.denominator W u v (s*it) it =
      (u-s)*InputInfinityAlgebra.linearCoefficient W (s*it) it
        (InputInfinityAlgebra.difference u v (s*it))
        (InputInfinityAlgebra.vertical v it)*z := by
  rw [mixed_denominator W u v s t l m r z it h hti,
    mixed_linearCoefficient W u v s t l m r z it h hti]
  ring

/-- The complete mixed-input triple is a scalar multiple of the new triple. -/
theorem mixed_coordinates_scale (W : WeierstrassCurve R) (u v s t l m r z it : R)
    (h : LineData W u v s t l m r z) (hti : t*it = 1) :
    let c := InputInfinityAlgebra.linearCoefficient W (s*it) it
      (InputInfinityAlgebra.difference u v (s*it)) (InputInfinityAlgebra.vertical v it)
    let e := InputInfinityAlgebra.denominator W u v (s*it) it
    let a := it*e-InputInfinityAlgebra.vertical v it*c
    InputInfinityAlgebra.coordinates W u v (s*it) it =
      fun k => a*(![r,-1-W.a₁*r-W.a₃*z,z] k) := by
  let c := InputInfinityAlgebra.linearCoefficient W (s*it) it
    (InputInfinityAlgebra.difference u v (s*it)) (InputInfinityAlgebra.vertical v it)
  let e := InputInfinityAlgebra.denominator W u v (s*it) it
  let d := InputInfinityAlgebra.difference u v (s*it)
  let q := InputInfinityAlgebra.vertical v it
  have hrel : (s-r)*e = (u-s)*c*z := mixed_cross_relation W u v s t l m r z it h hti
  have hd : d = m*((u-s)*it) := (mixed_direction u v s t l m it h.first h.second hti).1
  have hq : q = -l*((u-s)*it) := (mixed_direction u v s t l m it h.first h.second hti).2
  have hx : (s*it)*e-d*c = r*(it*e-q*c) := by
    rw [hd,hq]
    linear_combination it*hrel+(u-s)*it*c*h.third
  have hz : e = z*(it*e-q*c) := by
    rw [hq]
    linear_combination l*it*hrel-e*hti+e*it*h.second-e*it*h.third
  ext k
  fin_cases k
  · change (s*it)*e-d*c = (it*e-q*c)*r
    linear_combination hx
  · change -(it*e-q*c)-W.a₁*((s*it)*e-d*c)-W.a₃*e =
      (it*e-q*c)*(-1-W.a₁*r-W.a₃*z)
    linear_combination -W.a₁*hx-W.a₃*hz
  · change e = (it*e-q*c)*z
    linear_combination hz

def affineQuadratic (W : WeierstrassCurve R) (u s l m iv it : R) : R :=
  infinityQuadratic W l m-(u*iv+s*it)*m^2

theorem affine_quadratic_X (W : WeierstrassCurve R) (u v s t l m r z iv it : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1) :
    m*affineQuadratic W u s l m iv it = leadingDenominator W l*v*t*r := by
  have hd := infinity_firstCoefficient W u v s t l m r z h
  have hc := infinity_cube W u v s t l m r z h
  dsimp only [affineQuadratic]
  linear_combination hd-(u*iv+s*it)*hc-
    leadingDenominator W l*u*t*z*hvi-leadingDenominator W l*s*v*z*hti

theorem affine_quadratic_Y (W : WeierstrassCurve R) (u v s t l m r z iv it : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1) :
    l*affineQuadratic W u s l m iv it = m^2-leadingDenominator W l*v*t := by
  have hd := infinity_secondCoefficient W u v s t l m r z h
  have hc := infinity_cube W u v s t l m r z h
  dsimp only [affineQuadratic]
  linear_combination hd+(iv+it)*hc+
    (leadingDenominator W l*t*z-m^2)*hvi+
    (leadingDenominator W l*v*z-m^2)*hti+m^2*iv*h.first+m^2*it*h.second

/-- Unit v makes (l,m) unimodular, giving an explicit proportionality factor. -/
theorem affine_direction (u v l m d q iv : R)
    (hv : v = l*u+m) (hvi : v*iv = 1) (hline : m*q+l*d = 0) :
    d = m*((d-u*q)*iv) ∧ q = -l*((d-u*q)*iv) := by
  constructor
  · linear_combination -d*hvi+u*iv*hline+d*iv*hv
  · linear_combination -q*hvi+iv*hline+q*iv*hv

/-- Every cleared affine line triple is the same explicit scalar multiple. -/
theorem affine_coordinates_scale (W : WeierstrassCurve R) (u v s t l m r z iv it d q : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1)
    (hline : m*q+l*d = 0) :
    clearedAdditionPolynomialTriple W.a₁ W.a₂ W.a₃ (u*iv) (s*it) iv d q =
      fun k => (leadingDenominator W l*v*t*((d-u*q)*iv)^3)*
        (![r,-1-W.a₁*r-W.a₃*z,z] k) := by
  let k := (d-u*q)*iv
  have hd : d = m*k := (affine_direction u v l m d q iv h.first hvi hline).1
  have hq : q = -l*k := (affine_direction u v l m d q iv h.first hvi hline).2
  have hx := affine_quadratic_X W u v s t l m r z iv it h hvi hti
  have hy := affine_quadratic_Y W u v s t l m r z iv it h hvi hti
  have hz := infinity_cube W u v s t l m r z h
  have hquad : q^2+W.a₁*q*d-(W.a₂+u*iv+s*it)*d^2 =
      k^2*affineQuadratic W u s l m iv it := by
    rw [hd,hq]
    dsimp only [affineQuadratic, infinityQuadratic]
    ring
  ext b
  fin_cases b
  · change d*(q^2+W.a₁*q*d-(W.a₂+u*iv+s*it)*d^2) =
      leadingDenominator W l*v*t*k^3*r
    rw [hquad,hd]
    linear_combination k^3*hx
  · change -(q+W.a₁*d)*(q^2+W.a₁*q*d-(W.a₂+u*iv+s*it)*d^2)+
        (q*(u*iv)-d*iv-W.a₃*d)*d^2 =
      leadingDenominator W l*v*t*k^3*(-1-W.a₁*r-W.a₃*z)
    rw [hquad,hd,hq]
    linear_combination k^3*hy-W.a₁*k^3*hx-W.a₃*k^3*hz-
      m^2*k^3*hvi+m^2*k^3*iv*h.first
  · change d^3 = leadingDenominator W l*v*t*k^3*z
    rw [hd]
    linear_combination k^3*hz

theorem affine_secant_line (u v s t l m iv it : R)
    (hv : v = l*u+m) (ht : t = l*s+m) (hvi : v*iv = 1) (hti : t*it = 1) :
    m*(iv-it)+l*(u*iv-s*it) = 0 := by
  linear_combination hvi-hti-iv*hv+it*ht


private theorem tangent_line_polynomial (W : WeierstrassCurve R) (u v s t l m : R)
    (hv : v = l*u+m) (ht : t = l*s+m) :
    m*(u^2*t^2+u*s*v*t+s^2*v^2+W.a₂*(u*v*t^2+s*v^2*t)+
      W.a₄*v^2*t^2-W.a₁*v*t^2)+
    l*(v*t^2+v^2*t+W.a₁*s*v^2*t+W.a₃*v^2*t^2) =
      -(l*u+m)^3*(-leadingDenominator W l*(u^2+u*s+s^2)+
        quadraticCoefficient W l m*(u+s)+linearCoefficient W l m)+
      (l^3*(s^2+s*u+u^2)+3*l^2*m*(s+u)+3*l*m^2)*equation W u (l*u+m) := by
  rw [hv,ht,equation_line]
  dsimp only [leadingDenominator, quadraticCoefficient, linearCoefficient, constantCoefficient]
  ring

/-- The actual affine tangent-neighborhood pair also lies on the same line.
This is a divided-difference coefficient identity, without cancellation. -/
theorem affine_tangent_line (W : WeierstrassCurve R) (u v s t l m r z iv it : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1) :
    m*((u*iv)^2+(u*iv)*(s*it)+(s*it)^2+W.a₂*(u*iv+s*it)+W.a₄-W.a₁*iv)+
      l*(iv+it+W.a₁*(s*it)+W.a₃) = 0 := by
  have hdiv : -leadingDenominator W l*(u^2+u*s+s^2)+
      quadraticCoefficient W l m*(u+s)+linearCoefficient W l m = 0 := by
    rw [h.quadratic,h.linear]
    ring
  have hp : equation W u (l*u+m) = 0 := by
    rw [equation_line,h.quadratic,h.linear,h.constant]
    ring
  have hclear := tangent_line_polynomial W u v s t l m h.first h.second
  rw [hdiv,hp,mul_zero,mul_zero,add_zero] at hclear
  let d := iv+it+W.a₁*(s*it)+W.a₃
  let q := (u*iv)^2+(u*iv)*(s*it)+(s*it)^2+W.a₂*(u*iv+s*it)+W.a₄-W.a₁*iv
  have hd : d*v^2*t^2 = v*t^2+v^2*t+W.a₁*s*v^2*t+W.a₃*v^2*t^2 := by
    calc
      _ = v*t^2*(v*iv)+v^2*t*(t*it)+W.a₁*s*v^2*t*(t*it)+W.a₃*v^2*t^2 := by
        dsimp only [d]
        ring
      _ = _ := by rw [hvi,hti]; ring
  have hq : q*v^2*t^2 = u^2*t^2+u*s*v*t+s^2*v^2+
      W.a₂*(u*v*t^2+s*v^2*t)+W.a₄*v^2*t^2-W.a₁*v*t^2 := by
    calc
      _ = u^2*t^2*(v*iv)^2+u*s*v*t*(v*iv)*(t*it)+s^2*v^2*(t*it)^2+
          W.a₂*(u*v*t^2*(v*iv)+s*v^2*t*(t*it))+W.a₄*v^2*t^2-W.a₁*v*t^2*(v*iv) := by
        dsimp only [q]
        ring
      _ = _ := by rw [hvi,hti]; ring
  have hmul : (m*q+l*d)*v^2*t^2 = 0 := by
    calc
      _ = m*(q*v^2*t^2)+l*(d*v^2*t^2) := by ring
      _ = 0 := by rw [hq,hd]; exact hclear
  change m*q+l*d = 0
  calc
    _ = (m*q+l*d)*(v*iv)^2*(t*it)^2 := by rw [hvi,hti]; ring
    _ = ((m*q+l*d)*v^2*t^2)*iv^2*it^2 := by ring
    _ = 0 := by rw [hmul]; ring

/-- Scalar equality supplies every projective cross minor. -/
theorem cross_of_scale (P Q : Fin 3 → R) (a : R)
    (h : Q = fun k => a*P k) (i j : Fin 3) : P i*Q j = P j*Q i := by
  rw [h]
  ring

/-- The mixed-input comparison in the form required by chart adapters. -/
theorem mixed_coordinates_cross (W : WeierstrassCurve R) (u v s t l m r z it : R)
    (h : LineData W u v s t l m r z) (hti : t*it = 1) (i j : Fin 3) :
    (![r,-1-W.a₁*r-W.a₃*z,z] i)*InputInfinityAlgebra.coordinates W u v (s*it) it j =
      (![r,-1-W.a₁*r-W.a₃*z,z] j)*InputInfinityAlgebra.coordinates W u v (s*it) it i := by
  exact cross_of_scale _ _ _ (mixed_coordinates_scale W u v s t l m r z it h hti) i j

/-- The affine comparison covers either secant or tangent line data. -/
theorem affine_coordinates_cross (W : WeierstrassCurve R) (u v s t l m r z iv it d q : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1)
    (hline : m*q+l*d = 0) (i j : Fin 3) :
    (![r,-1-W.a₁*r-W.a₃*z,z] i)*
        clearedAdditionPolynomialTriple W.a₁ W.a₂ W.a₃ (u*iv) (s*it) iv d q j =
      (![r,-1-W.a₁*r-W.a₃*z,z] j)*
        clearedAdditionPolynomialTriple W.a₁ W.a₂ W.a₃ (u*iv) (s*it) iv d q i := by
  exact cross_of_scale _ _ _
    (affine_coordinates_scale W u v s t l m r z iv it d q h hvi hti hline) i j

end VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
