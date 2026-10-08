import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAlgebra

/-! # Uniqueness of the actual both-infinite line and third point

Only the two denominator inverses already present on the constructed chart
are used. This applies to two copies of the chart over a common source and
does not cancel either input-coordinate difference.
-/
namespace VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
open BothInfinityAlgebra
variable {R : Type*} [CommRing R]

theorem LineData.slope_equation (W : WeierstrassCurve R)
    (u v s t l m r z : R) (h : LineData W u v s t l m r z) :
    l*differenceDenominator W u v t-differenceNumerator W u s t = 0 := by
  have hd : -leadingDenominator W l*(u^2+u*s+s^2) +
      quadraticCoefficient W l m*(u+s)+linearCoefficient W l m = 0 := by
    rw [h.quadratic,h.linear]
    ring
  rw [line_divided_difference, ← h.first, ← h.second] at hd
  exact hd

/-- All line and output coefficients are uniquely determined on the real chart. -/
theorem LineData.unique (W : WeierstrassCurve R)
    (u v s t l m r z l' m' r' z' i j : R)
    (h : LineData W u v s t l m r z)
    (h' : LineData W u v s t l' m' r' z')
    (hi : differenceDenominator W u v t*i = 1)
    (hj : leadingDenominator W l*j = 1) :
    l = l' ∧ m = m' ∧ r = r' ∧ z = z' := by
  have he := LineData.slope_equation W u v s t l m r z h
  have he' := LineData.slope_equation W u v s t l' m' r' z' h'
  have hl : l = l' := by
    linear_combination i*he-i*he'-(l-l')*hi
  have hm : m = m' := by
    linear_combination -h.first+h'.first-u*hl
  have hq' := h'.quadratic
  rw [← hl, ← hm] at hq'
  have hr : r = r' := by
    linear_combination j*hq'-j*h.quadratic-(r-r')*hj
  have hz : z = z' := by
    rw [h.third, h'.third, hl, hm, hr]
  exact ⟨hl,hm,hr,hz⟩
end VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
