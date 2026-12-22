import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAlgebra

/-! # Genuine inverse pairs on the actual line

The divided-difference intercept vanishes for a point and its reflected point.
The binary cubic coefficients then force the residual point to be the origin,
using only the two inverses already present in the actual addition chart.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
open BothInfinityAlgebra
variable {R : Type*} [CommRing R]

theorem inverse_intercept (W : WeierstrassCurve R) (u v s t n i : R)
    (hq : equation W s t = 0)
    (hn : n = -1-W.a₁*u-W.a₃*v)
    (hu : s*n = u) (hv : t*n = v)
    (hi : differenceDenominator W u v t*i = 1) :
    t-(differenceNumerator W u s t*i)*s = 0 := by
  have he : t*differenceDenominator W u v t-s*differenceNumerator W u s t = 0 := by
    rw [← hu, ← hv] at hn ⊢
    dsimp only [differenceDenominator, differenceNumerator, equation] at hq ⊢
    linear_combination (n^2+n+1)*hq-n*t*hn
  linear_combination i*he-t*hi

theorem LineData.inverse_third_zero (W : WeierstrassCurve R) (u v s t l m r z j : R)
    (h : LineData W u v s t l m r z)
    (hm : m = 0)
    (hn : s*(-1-W.a₁*u-W.a₃*v) = u)
    (hj : leadingDenominator W l*j = 1) : r = 0 ∧ z = 0 := by
  have hp : v = l*u := by simpa only [hm, add_zero] using! h.first
  have hrel : u+s+u*s*(W.a₁+W.a₃*l) = 0 := by
    rw [hp] at hn
    linear_combination -hn
  have hc : leadingDenominator W l*u*s*r = 0 := by
    simpa only [hm, constantCoefficient, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero] using h.constant.symm
  have husr : u*s*r = 0 := by
    linear_combination j*hc-u*s*r*hj
  have hsr : (u+s)*r = 0 := by
    linear_combination r*hrel-(W.a₁+W.a₃*l)*husr
  have hl := h.linear
  have hq := h.quadratic
  rw [hm] at hl hq
  dsimp only [linearCoefficient, quadraticCoefficient] at hl hq
  have hrD : leadingDenominator W l*r = 0 := by
    linear_combination (W.a₁+W.a₃*l)*hl-hq-
      leadingDenominator W l*hrel-
      leadingDenominator W l*(W.a₁+W.a₃*l)*hsr
  have hr : r = 0 := by
    linear_combination j*hrD-r*hj
  exact ⟨hr, by rw [h.third, hr, hm, mul_zero, add_zero]⟩

end VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
