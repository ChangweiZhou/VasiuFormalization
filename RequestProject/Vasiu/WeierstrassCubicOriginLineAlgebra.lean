import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAlgebra

/-! # The actual line through the origin returns the other input

The coefficient identities prove the projective cross minors using only the
leading denominator inverse already present on the both-infinite chart.
-/
namespace VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
open BothInfinityAlgebra
variable {R : Type*} [CommRing R]

theorem LineData.origin_intercept (W : WeierstrassCurve R)
    (s t l m r z : R) (h : LineData W 0 0 s t l m r z) : m = 0 := by
  simpa only [mul_zero, zero_add] using! h.first.symm

theorem LineData.origin_coordinates_cross (W : WeierstrassCurve R)
    (s t l m r z j : R) (h : LineData W 0 0 s t l m r z)
    (hj : leadingDenominator W l*j = 1) (i k : Fin 3) :
    (![r,-1-W.a₁*r-W.a₃*z,z] i)*(![s,1,t] k) =
      (![r,-1-W.a₁*r-W.a₃*z,z] k)*(![s,1,t] i) := by
  have hm := LineData.origin_intercept W s t l m r z h
  have hq : W.a₁*l+W.a₃*l^2 = leadingDenominator W l*(s+r) := by
    simpa only [quadraticCoefficient,hm,mul_zero,sub_zero,zero_add] using! h.quadratic
  have hl : l = -leadingDenominator W l*(s*r) := by
    simpa only [linearCoefficient,hm,mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      add_zero,sub_zero,zero_add] using h.linear
  have hrD : leadingDenominator W l*(r+s+W.a₁*s*r+W.a₃*s*z) = 0 := by
    rw [h.third,hm,add_zero]
    linear_combination -hq+(W.a₁+W.a₃*l)*hl
  have hrH : r+s+W.a₁*s*r+W.a₃*s*z = 0 := by
    linear_combination j*hrD-(r+s+W.a₁*s*r+W.a₃*s*z)*hj
  have hr : r = s*(-1-W.a₁*r-W.a₃*z) := by
    linear_combination hrH
  have hz : z = t*(-1-W.a₁*r-W.a₃*z) := by
    calc
      z = l*r := by rw [h.third,hm,add_zero]
      _ = l*(s*(-1-W.a₁*r-W.a₃*z)) := congrArg (fun q => l*q) hr
      _ = t*(-1-W.a₁*r-W.a₃*z) := by rw [h.second,hm,add_zero]; ring
  fin_cases i <;> fin_cases k <;> dsimp
  all_goals first | rfl | linear_combination hr | linear_combination -hr |
    linear_combination hz | linear_combination -hz |
    linear_combination t*hr-s*hz | linear_combination s*hz-t*hr
end VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
