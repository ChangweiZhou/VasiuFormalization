import RequestProject.Vasiu.WeierstrassWeightedThreeDivisionResidue
import RequestProject.Vasiu.WeierstrassCuspidalThreeDivisionSpecialization
import RequestProject.Vasiu.ShortThreeDivisionRootDivisibilityUpgrade
import RequestProject.Vasiu.NativeMinimalShortCoefficientObstruction

/-! Additive-coefficient exclusion for a native minimal short equation with
actual split three-division polynomial and actual four point equations.
The split polynomial remains an explicit input; it is not inferred from an
abstract marking here. Multiplicative reduction is NOT excluded.
-/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
open Polynomial WeierstrassCurve
open WeierstrassSplitThreeDivisionCoefficientDivisibility
open WeierstrassWeightedThreeDivisionScaling
open WeierstrassCuspidalThreeDivisionSpecialization
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- No chosen uniformizer is an input: it is obtained from the native DVR.
The actual discriminant nonvanishing is essential to the minimality step. -/
theorem nativeMinimal_split_threeDivision_not_cuspidal
    (W : WeierstrassCurve R) [W.IsShortNF]
    [WeierstrassCurve.IsMinimal R (W.baseChange K)]
    (hΔ : (W.baseChange K).Δ ≠ 0) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (xs ys : Fin 4 → R)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (hy : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    ¬ (W.a₄ ∈ IsLocalRing.maximalIdeal R ∧ W.a₆ ∈ IsLocalRing.maximalIdeal R) := by
  rintro ⟨hA, hB⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_prime R
  have hspan := hπ.irreducible.maximalIdeal_eq
  have hπm : π ∈ IsLocalRing.maximalIdeal R := by
    rw [hspan]
    exact Ideal.subset_span (by simp)
  have h3res : (3 : IsLocalRing.ResidueField R) ≠ 0 := by
    have hu := h3.map (IsLocalRing.residue R)
    rw [show IsLocalRing.residue R (3 : R) = (3 : IsLocalRing.ResidueField R) from
      map_natCast (IsLocalRing.residue R) 3] at hu
    exact hu.ne_zero
  have hroot : ∀ i, W.Ψ₃.eval (xs i) = 0 := by
    intro i
    rw [hs]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    have hz : (∏ j : Fin 4, (xs i - xs j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hz, mul_zero]
  have hx : ∀ i, π ∣ xs i := by
    intro i
    have hm := short_threeDivision_coordinates_mem_maximalIdeal W h3res hA hB
      (hroot i) (hy i)
    apply Ideal.mem_span_singleton.mp
    rw [← hspan]
    exact hm.1
  have h23 := coefficients_divisible W h2 h3 π xs hs hx
  have h34 := coefficients_divisibility_upgrade W h2 h3 π hπ h23.1 h23.2 xs ys hx hs hy
  have hx2 : ∀ i, π ^ 2 ∣ xs i := fun i =>
    short_threeDivision_root_square_dvd W hπ h3 h34.1 h34.2 (hx i) (hroot i)
  have h46 := coefficients_divisible W h2 h3 (π ^ 2) xs hs hx2
  apply nativeMinimal_short_not_weighted_divisible R W hΔ
    W.a₁_of_isShortNF W.a₂_of_isShortNF W.a₃_of_isShortNF π hπ.ne_zero hπm
  simpa only [← pow_mul] using! h46

end VasiuICM
#print axioms VasiuICM.nativeMinimal_split_threeDivision_not_cuspidal
