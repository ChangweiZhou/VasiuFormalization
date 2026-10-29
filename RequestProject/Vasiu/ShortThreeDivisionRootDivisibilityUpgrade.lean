import RequestProject.Vasiu.WeierstrassSplitThreeDivisionCubicRoots
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! Exact second valuation step for short three-division roots. This uses
explicit coefficient divisibilities, not a conclusion about good reduction. -/
namespace VasiuICM
open WeierstrassCurve WeierstrassSplitThreeDivisionCubicRoots
variable {R : Type*} [CommRing R] [IsDomain R]

theorem short_threeDivision_root_square_dvd (W : WeierstrassCurve R) [W.IsShortNF]
    {π x : R} (hπ : Prime π) (h3 : IsUnit (3 : R))
    (hA : π ^ 3 ∣ W.a₄) (hB : π ^ 4 ∣ W.a₆)
    (hx : π ∣ x) (hroot : W.Ψ₃.eval x = 0) : π ^ 2 ∣ x := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨z, rfl⟩ := hx
  have he : 3 * z ^ 4 + 6 * π * a * z ^ 2 + 12 * π * b * z - π ^ 2 * a ^ 2 = 0 := by
    apply (mul_left_cancel₀ (pow_ne_zero 4 hπ.ne_zero))
    have hr := hroot
    simp only [WeierstrassCurve.Ψ₃, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      W.b₂_of_isShortNF, W.b₄_of_isShortNF, W.b₆_of_isShortNF,
      W.b₈_of_isShortNF, ha, hb] at hr
    linear_combination hr
  have hd : π ∣ 3 * z ^ 4 := by
    refine ⟨π * a ^ 2 - 6 * a * z ^ 2 - 12 * b * z, ?_⟩
    linear_combination he
  have hz4 : π ∣ z ^ 4 := (hπ.dvd_mul.mp hd).resolve_left
    (fun hh => hπ.not_unit (isUnit_of_dvd_unit hh h3))
  obtain ⟨w, hw⟩ := hπ.dvd_of_dvd_pow hz4
  refine ⟨w, ?_⟩
  rw [hw]
  ring

end VasiuICM
#print axioms VasiuICM.short_threeDivision_root_square_dvd
