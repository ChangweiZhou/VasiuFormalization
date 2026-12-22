import RequestProject.Vasiu.WeierstrassWeightedThreeDivisionScaling
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The actual y-equations force the weighted residue equation to be cuspidal.
No residue cubic-root premise is supplied; it is derived from the integral
points and prime-cube divisibility of their y-coordinate squares.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.WeierstrassWeightedThreeDivisionScaling
open Polynomial WeierstrassCurve
open VasiuICM.WeierstrassSplitThreeDivisionCubicRoots
variable {R k : Type*} [CommRing R] [IsDomain R] [Field k]

theorem weighted_coefficients_residue_zero (f : R →+* k)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (W V : WeierstrassCurve R) [W.IsShortNF] [V.IsShortNF]
    (π : R) (hπ : Prime π) (hfπ : f π = 0)
    (hA : W.a₄ = π ^ 2 * V.a₄) (hB : W.a₆ = π ^ 3 * V.a₆)
    (xs ys zs : Fin 4 → R) (hx : ∀ i, xs i = π * zs i)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hy : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    f V.a₄ = 0 ∧ f V.a₆ = 0 := by
  have hsV := scaled_threeDivision_split W V π hπ.ne_zero hA hB xs zs hx hs
  letI : (V.map f).IsShortNF := by
    constructor <;> simp [WeierstrassCurve.map, V.a₁_of_isShortNF,
      V.a₂_of_isShortNF, V.a₃_of_isShortNF]
  have hf3 : f (3 : R) = (3 : k) := map_natCast f 3
  have hsF : (V.map f).Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (f (zs i))) := by
    have hm := congrArg (Polynomial.map f) hsV
    simpa only [WeierstrassCurve.map_Ψ₃, Polynomial.map_mul,
      Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      hf3] using hm
  have hcubic : ∀ i : Fin 4,
      f (zs i) ^ 3 + (V.map f).a₄ * f (zs i) + (V.map f).a₆ = 0 := by
    intro i
    obtain ⟨w, _, hw⟩ := scaled_point_cubic W V π hπ hA hB (hx i) (hy i)
    have hm := congrArg f hw
    simpa [WeierstrassCurve.map, hfπ] using! hm
  exact coefficients_eq_zero_of_split_threeDivision_cubic_roots
    (V.map f) h2 h3 (fun i => f (zs i)) hsF hcubic

/-- One genuine valuation upgrade from the weighted point equations. -/
theorem coefficients_divisibility_upgrade [IsDiscreteValuationRing R]
    (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (π : R) (hπ : Prime π)
    (hA : π ^ 2 ∣ W.a₄) (hB : π ^ 3 ∣ W.a₆)
    (xs ys : Fin 4 → R) (hx : ∀ i, π ∣ xs i)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hy : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    π ^ 3 ∣ W.a₄ ∧ π ^ 4 ∣ W.a₆ := by
  classical
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  choose zs hz using hx
  let V : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
  letI : V.IsShortNF := ⟨rfl, rfl, rfl⟩
  have hspan := hπ.irreducible.maximalIdeal_eq
  have hπmem : π ∈ IsLocalRing.maximalIdeal R := by
    rw [hspan]
    exact Ideal.subset_span (by simp)
  have h2f : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h2.map (IsLocalRing.residue R)).ne_zero
  have h3f : (3 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h3.map (IsLocalRing.residue R)).ne_zero
  have hv := weighted_coefficients_residue_zero (IsLocalRing.residue R) h2f h3f
    W V π hπ ((IsLocalRing.residue_eq_zero_iff π).mpr hπmem) ha hb xs ys zs hz hs hy
  have hva : π ∣ a := by
    apply Ideal.mem_span_singleton.mp
    rw [← hspan]
    exact (IsLocalRing.residue_eq_zero_iff a).mp hv.1
  have hvb : π ∣ b := by
    apply Ideal.mem_span_singleton.mp
    rw [← hspan]
    exact (IsLocalRing.residue_eq_zero_iff b).mp hv.2
  obtain ⟨a', ha'⟩ := hva
  obtain ⟨b', hb'⟩ := hvb
  constructor
  · refine ⟨a', ?_⟩
    rw [ha, ha']
    ring
  · refine ⟨b', ?_⟩
    rw [hb, hb']
    ring

end VasiuICM.WeierstrassWeightedThreeDivisionScaling
#print axioms VasiuICM.WeierstrassWeightedThreeDivisionScaling.weighted_coefficients_residue_zero
#print axioms VasiuICM.WeierstrassWeightedThreeDivisionScaling.coefficients_divisibility_upgrade
