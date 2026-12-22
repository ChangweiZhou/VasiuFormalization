import RequestProject.Vasiu.WeierstrassSingularShortNormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Three-division points on a cuspidal short residue equation specialize to
its singular origin. This is valuation input, not exclusion of additive
reduction: a point reducing to a singular point is not a contradiction.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization
open WeierstrassCurve Polynomial
open VasiuICM.WeierstrassSingularShortNormalForms

lemma cusp_threeDivision_root_zero {k : Type*} [Field k] (h3 : (3 : k) ≠ 0)
    {x : k} (hx : (cusp (F := k)).Ψ₃.eval x = 0) : x = 0 := by
  have h : 3 * x ^ 4 = 0 := by
    simpa [WeierstrassCurve.Ψ₃, cusp, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] using hx
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left h3)

lemma cusp_threeDivision_point_origin {k : Type*} [Field k] (h3 : (3 : k) ≠ 0)
    {x y : k} (hx : (cusp (F := k)).Ψ₃.eval x = 0)
    (hy : (cusp (F := k)).toAffine.Equation x y) : x = 0 ∧ y = 0 := by
  have hx0 := cusp_threeDivision_root_zero h3 hx
  refine ⟨hx0, ?_⟩
  have hy0 : y ^ 2 = 0 := by simpa [cusp_equation, hx0] using! hy
  exact eq_zero_of_pow_eq_zero hy0

/-- Actual specialization of integral coordinates under a ring homomorphism.
The two vanishing coefficient hypotheses say the short residue equation is
literally cuspidal; no hypothesis about nonsingularity of specialization is added. -/
theorem short_threeDivision_specializes_to_origin
    {R k : Type*} [CommRing R] [Field k] (f : R →+* k)
    (W : WeierstrassCurve R) [W.IsShortNF] (h3 : (3 : k) ≠ 0)
    (hA : f W.a₄ = 0) (hB : f W.a₆ = 0)
    {x y : R} (hx : W.Ψ₃.eval x = 0) (hy : W.toAffine.Equation x y) :
    f x = 0 ∧ f y = 0 := by
  have hf3 : f (3 : R) = (3 : k) := map_natCast f 3
  have hp := congrArg f hx
  have hp' : 3 * (f x) ^ 4 = 0 := by
    simpa [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      hA, hB, hf3] using hp
  have hx0 : f x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hp').resolve_left h3)
  have hy' := congrArg f ((Affine.equation_iff (W := W.toAffine) x y).mp hy)
  have hy0 : (f y) ^ 2 = 0 := by
    simpa [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
      hA, hB, hx0] using hy'
  exact ⟨hx0, eq_zero_of_pow_eq_zero hy0⟩

/-- Over a local integral coefficient ring, cusp specialization places both
coordinates in the actual maximal ideal. -/
theorem short_threeDivision_coordinates_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve R) [W.IsShortNF]
    (h3 : (3 : IsLocalRing.ResidueField R) ≠ 0)
    (hA : W.a₄ ∈ IsLocalRing.maximalIdeal R)
    (hB : W.a₆ ∈ IsLocalRing.maximalIdeal R)
    {x y : R} (hx : W.Ψ₃.eval x = 0) (hy : W.toAffine.Equation x y) :
    x ∈ IsLocalRing.maximalIdeal R ∧ y ∈ IsLocalRing.maximalIdeal R := by
  have h := short_threeDivision_specializes_to_origin (IsLocalRing.residue R) W h3
    ((IsLocalRing.residue_eq_zero_iff W.a₄).mpr hA)
    ((IsLocalRing.residue_eq_zero_iff W.a₆).mpr hB) hx hy
  exact ⟨(IsLocalRing.residue_eq_zero_iff x).mp h.1, (IsLocalRing.residue_eq_zero_iff y).mp h.2⟩

end VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization
#print axioms VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization.cusp_threeDivision_point_origin
#print axioms VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization.short_threeDivision_specializes_to_origin
#print axioms VasiuICM.WeierstrassCuspidalThreeDivisionSpecialization.short_threeDivision_coordinates_mem_maximalIdeal
