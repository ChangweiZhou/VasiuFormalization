import RequestProject.Vasiu.StandardModularFineLevelThreeUniversalProperty
import RequestProject.Vasiu.LevelThreeNormalForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
/-!
# Ring-valued normalization of a marked Deuring chart

The denominator identity from the field classification, multiplied by 27,
proves invertibility over an arbitrary commutative ring with 3 invertible.
No domain, reducedness, or field assumption is used. The resulting scale
constructs a point of the fixed level-three coordinate ring and identifies
its universal curve and both sections over every commutative Q-algebra.

The input is a Deuring chart with the displayed division-polynomial equation
and a unit abscissa. Producing such charts from intrinsic elliptic families,
and proving their descent, remain separate mathematical obligations.
-/

namespace VasiuICM.StandardModularRingNormalization
variable {R : Type*} [CommRing R]

theorem normalization_denominators_units {a1 a3 x y : R}
    (h3 : IsUnit (3 : R)) (ha3 : IsUnit a3)
    (hsm : IsUnit (a1 ^ 3 - 27 * a3))
    (hcurve : y ^ 2 + a1*x*y+a3*y=x^3)
    (hpsi : 3*x^3+a1^2*x^2+3*a1*a3*x+3*a3^2=0) :
    IsUnit (a1^2*y+6*x*y+3*a3*x) ∧ IsUnit (3*x^2-a1*y) := by
  set NN : R := 3*x^2-a1*y with hNdef
  set DD : R := a1^2*y+6*x*y+3*a3*x with hDdef
  have key : DD * ((27 : R) * x ^ 2 * y * a1 ^ 3 + (-162 : R) * x ^ 2 * y * a3 +
      (-3 : R) * x ^ 2 * a1 ^ 6 + (63 : R) * x ^ 2 * a1 ^ 3 * a3 +
      (-81 : R) * x ^ 2 * a3 ^ 2 + (6 : R) * x * y * a1 ^ 5 +
      (-27 : R) * x * y * a1 ^ 2 * a3 + (-1 : R) * x * a1 ^ 8 +
      (27 : R) * x * a1 ^ 5 * a3 + (-135 : R) * x * a1 ^ 2 * a3 ^ 2 +
      (-1 : R) * y * a1 ^ 7 + (45 : R) * y * a1 ^ 4 * a3 +
      (-270 : R) * y * a1 * a3 ^ 2 + (-1 : R) * a1 ^ 7 * a3 +
      (18 : R) * a1 ^ 4 * a3 ^ 2 + (27 : R) * a1 * a3 ^ 3)
      = 27 * a3 ^ 4 * (a1 ^ 3 - 27 * a3) := by
    rw [hDdef]
    linear_combination ((162 : R) * x ^ 3 * a1 ^ 3 + (-972 : R) * x ^ 3 * a3 +
        (63 : R) * x ^ 2 * a1 ^ 5 + (-324 : R) * x ^ 2 * a1 ^ 2 * a3 +
        (243 : R) * x * a1 ^ 4 * a3 + (-1620 : R) * x * a1 * a3 ^ 2 +
        (-1 : R) * a1 ^ 9 + (45 : R) * a1 ^ 6 * a3 +
        (-270 : R) * a1 ^ 3 * a3 ^ 2) * hcurve
      + ((54 : R) * x ^ 3 * a1 ^ 3 + (-324 : R) * x ^ 3 * a3 +
        (3 : R) * x ^ 2 * a1 ^ 5 + (-54 : R) * x * y * a1 ^ 4 +
        (324 : R) * x * y * a1 * a3 + (-1 : R) * x * a1 ^ 7 +
        (27 : R) * x * a1 ^ 4 * a3 + (-216 : R) * x * a1 * a3 ^ 2 +
        (-9 : R) * y * a1 ^ 6 + (99 : R) * y * a1 ^ 3 * a3 +
        (-9 : R) * a1 ^ 3 * a3 ^ 2 + (243 : R) * a3 ^ 3) * hpsi

  have h27 : IsUnit (27 : R) := by
    convert h3.pow 3 using 1
    norm_num
  have hD : IsUnit DD := isUnit_of_mul_isUnit_left
    (key.symm ▸ (h27.mul (ha3.pow 4)).mul hsm)
  have hprod : NN * (3*x*NN-a1*DD) = DD^2 := by
    rw [hNdef,hDdef]
    linear_combination ((-36 : R)*x^2-3*x*a1^2)*hcurve-3*x^2*hpsi
  have hN : IsUnit NN := isUnit_of_mul_isUnit_left (hprod.symm ▸ hD.pow 2)
  exact ⟨hD,hN⟩

theorem exists_normalization_scale {a1 a3 x y : R}
    (h3 : IsUnit (3 : R)) (ha3 : IsUnit a3)
    (hsm : IsUnit (a1 ^ 3 - 27 * a3))
    (hcurve : y^2+a1*x*y+a3*y=x^3)
    (hpsi : 3*x^3+a1^2*x^2+3*a1*a3*x+3*a3^2=0) :
    ∃ v : Rˣ, 3*x*(v:R)^2-a1*(v:R)-1=0 ∧
      3*x*y*(v:R)^3+(y+a3)*(v:R)-x=0 := by
  set NN : R := 3*x^2-a1*y with hNdef
  set DD : R := a1^2*y+6*x*y+3*a3*x with hDdef
  obtain ⟨hD,hN⟩ := normalization_denominators_units h3 ha3 hsm hcurve hpsi
  obtain ⟨d,hd⟩ := hD
  obtain ⟨n,hn⟩ := hN
  let v : Rˣ := n*d⁻¹
  have hvD : (v:R)*DD=NN := by
    change (↑(n*d⁻¹) : R) * (a1^2*y+6*x*y+3*a3*x) = 3*x^2-a1*y
    rw [← hd, ← hn]
    simp [mul_assoc]
  have hE2 : 3*x*NN^2-a1*NN*DD-DD^2=0 := by
    rw [hNdef,hDdef]
    linear_combination ((-36:R)*x^2-3*x*a1^2)*hcurve-3*x^2*hpsi
  have hE1 : 3 * x * y * NN ^ 3 + (y + a3) * NN * DD ^ 2 - x * DD ^ 3 = 0 := by
    rw [hNdef, hDdef]
    linear_combination ((-9 : R) * x ^ 5 * a1 + (-108 : R) * x ^ 4 * y +
        (-6 : R) * x ^ 4 * a1 ^ 3 + (-9 : R) * x ^ 3 * y * a1 ^ 2 +
        (-1 : R) * x ^ 3 * a1 ^ 5 + (-9 : R) * x ^ 3 * a1 ^ 2 * a3 +
        (-36 : R) * x ^ 2 * y ^ 2 * a1 + (-36 : R) * x ^ 2 * y * a1 * a3 +
        (-3 : R) * x ^ 2 * a1 ^ 4 * a3 + (-9 : R) * x ^ 2 * a1 * a3 ^ 2 +
        (-15 : R) * x * y ^ 2 * a1 ^ 3 + (-3 : R) * x * y * a1 ^ 3 * a3 +
        (-3 : R) * x * a1 ^ 3 * a3 ^ 2 + (-1 : R) * y ^ 2 * a1 ^ 5) * hcurve
      + ((-3 : R) * x ^ 5 * a1 + (-9 : R) * x ^ 4 * y + (-1 : R) * x ^ 4 * a1 ^ 3 +
        (3 : R) * x ^ 3 * y * a1 ^ 2 + (1 : R) * x ^ 2 * y * a1 ^ 4 +
        (1 : R) * x * y * a1 ^ 3 * a3) * hpsi

  refine ⟨v, ?_, ?_⟩
  · apply (show IsUnit DD from ⟨d,hd⟩).pow 2 |>.mul_left_cancel
    rw [mul_zero]
    calc
      DD^2*(3*x*(v:R)^2-a1*(v:R)-1) =
        3*x*((v:R)*DD)^2-a1*((v:R)*DD)*DD-DD^2 := by ring
      _ = 0 := by rw [hvD]; exact hE2
  · apply (show IsUnit DD from ⟨d,hd⟩).pow 3 |>.mul_left_cancel
    rw [mul_zero]
    calc
      DD^3*(3*x*y*(v:R)^3+(y+a3)*(v:R)-x) =
        3*x*y*((v:R)*DD)^3+(y+a3)*((v:R)*DD)*DD^2-x*DD^3 := by ring
      _ = 0 := by rw [hvD]; exact hE1


open StandardModularFineLevelThreeScheme
theorem exists_normalized_ring_parameters [Algebra ℚ R] {a1 a3 x y : R}
    (ha3 : IsUnit a3) (hsm : IsUnit (a1^3-27*a3)) (hx : IsUnit x)
    (hcurve : y^2+a1*x*y+a3*y=x^3)
    (hpsi : 3*x^3+a1^2*x^2+3*a1*a3*x+3*a3^2=0) :
    ∃ (v : Rˣ) (f : CoordinateRing →+* R),
      3*f c-1=(v:R)*a1 ∧
      -3*(f c)^2-f b-3*f b*f c=(v:R)^3*a3 ∧
      f c=(v:R)^2*x ∧ f b+f c=(v:R)^3*y := by
  have h3 : IsUnit (3:R) := by
    simpa only [map_ofNat] using! (isUnit_iff_ne_zero.mpr (by norm_num : (3:ℚ) ≠ 0)).map
      (algebraMap ℚ R)
  obtain ⟨v,hv2,hv3⟩ := exists_normalization_scale h3 ha3 hsm hcurve hpsi
  let beta : R := (v:R)^3*y-(v:R)^2*x
  let gamma : R := (v:R)^2*x
  have hg : IsUnit gamma := v.isUnit.pow 2 |>.mul hx
  have hA1 : 3*gamma-1=(v:R)*a1 := by
    dsimp [gamma]
    linear_combination hv2
  have hA3 : -3*gamma^2-beta-3*beta*gamma=(v:R)^3*a3 := by
    dsimp [beta,gamma]
    linear_combination (-(v:R)^2)*hv3
  have hsmEq : (3*gamma-1)^3-27*(-3*gamma^2-beta-3*beta*gamma) =
      (v:R)^3*(a1^3-27*a3) := by
    rw [hA1,hA3]
    ring
  have hquad : 3*beta^2+3*beta*gamma+gamma^2=0 := by
    apply hg.mul_left_cancel
    rw [mul_zero]
    dsimp [beta,gamma] at *
    linear_combination (-(v:R)^6)*hcurve -
      ((v:R)^2*x)*((v:R)^3*y)*hA1 - ((v:R)^3*y)*hA3
  have hrel : beta^3=(beta+gamma)^3 := by
    linear_combination (-gamma)*hquad
  have hden : IsUnit (affineParameterEval beta gamma hrel denominatorBase) := by
    have he : affineParameterEval beta gamma hrel denominatorBase =
        gamma * (-3*gamma^2-beta-3*beta*gamma) *
          ((3*gamma-1)^3-27*(-3*gamma^2-beta-3*beta*gamma)) := by
      simp [denominatorBase, smoothFactorBase, a1Base, a3Base, bBase, cBase,
        affineParameterEval, parameterEval, bPolynomial, cPolynomial, map_ofNat]
    rw [he,hsmEq,hA3]
    exact (hg.mul (v.isUnit.pow 3 |>.mul ha3)).mul (v.isUnit.pow 3 |>.mul hsm)
  let f := coordinateRingMap beta gamma hrel hden
  have hb : f b = beta := coordinateRingMap_b beta gamma hrel hden
  have hc : f c = gamma := coordinateRingMap_c beta gamma hrel hden
  refine ⟨v,f,?_,?_,?_,?_⟩
  · rw [hc]; exact hA1
  · rw [hb,hc]; exact hA3
  · exact hc
  · rw [hb,hc]; dsimp [beta,gamma]; ring


theorem tangent_denominator_isUnit {a1 a3 x y : R}
    (h3 : IsUnit (3:R)) (ha3 : IsUnit a3)
    (hsm : IsUnit (a1^3-27*a3))
    (hcurve : y^2+a1*x*y+a3*y=x^3)
    (hpsi : 3*x^3+a1^2*x^2+3*a1*a3*x+3*a3^2=0) :
    IsUnit (2*y+a1*x+a3) := by
  obtain ⟨_,hN⟩ := normalization_denominators_units h3 ha3 hsm hcurve hpsi
  have he : (a1^2*y+6*x*y+3*a3*x)*(2*y+a1*x+a3)=(3*x^2-a1*y)^2 := by
    linear_combination (a1^2+12*x)*hcurve+x*hpsi
  exact isUnit_of_mul_isUnit_right (he.symm ▸ hN.pow 2)

open WeierstrassCurve LevelThreeNormalForm
theorem exists_ring_classification [Algebra ℚ R] {a1 a3 x y : R}
    (ha3 : IsUnit a3) (hsm : IsUnit (a1^3-27*a3)) (hx : IsUnit x)
    (hcurve : y^2+a1*x*y+a3*y=x^3)
    (hpsi : 3*x^3+a1^2*x^2+3*a1*a3*x+3*a3^2=0) :
    ∃ (V : VariableChange R) (f : CoordinateRing →+* R),
      V • normalForm a1 a3 = universalCurve.map f ∧
      vcX V 0 = 0 ∧ vcY V 0 0 = 0 ∧
      vcX V x = f c ∧ vcY V x y = f b + f c := by
  obtain ⟨v,f,h1,h3,hx',hy⟩ := exists_normalized_ring_parameters ha3 hsm hx hcurve hpsi
  let V : VariableChange R := ⟨v⁻¹,0,0,0⟩
  have hu : ((V.u⁻¹ : Rˣ) : R) = (v:R) := by simp [V]
  have hf1 : f StandardModularFineLevelThreeScheme.a1 = 3*f c-1 := by
    calc
      _ = f (3*c-1) := congrArg f a1_formula
      _ = _ := by rw [f.map_sub, f.map_mul, map_ofNat f, f.map_one]
  refine ⟨V,f,?_,?_,?_,?_,?_⟩
  · apply WeierstrassCurve.ext <;>
      simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, normalForm, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆, universalCurve, hu]
    all_goals simp only [V, mul_zero, add_zero, sub_zero, map_zero, zero_mul,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
    · exact h1.symm.trans hf1.symm
    · rw [a3_formula, f.map_sub, f.map_sub, f.map_mul, f.map_mul, f.map_mul, f.map_neg,
        map_pow f, map_ofNat f]
      exact h3.symm
  · simp [vcX,V]
  · simp [vcY,V]
  · simpa [vcX,V] using! hx'.symm
  · simpa [vcY,V] using! hy.symm

end VasiuICM.StandardModularRingNormalization

