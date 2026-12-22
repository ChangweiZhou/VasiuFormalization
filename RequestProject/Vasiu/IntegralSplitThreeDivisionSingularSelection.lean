import RequestProject.Vasiu.SplitThreeDivisionSingularPointSelection
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! An actual integral split polynomial and its actual integral points select a
point with singular residue. No reduction group law is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.SplitThreeDivisionSingularPointSelection
open WeierstrassCurve Polynomial
variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem exists_singular_residue_listed_point (W : WeierstrassCurve R) [W.IsShortNF]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hΔ : ¬ IsUnit W.Δ) (hc : IsUnit W.c₄) (xs ys : Fin 4 → R)
    (hs : W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)))
    (he : ∀ i, W.toAffine.Equation (xs i) (ys i)) :
    ∃ i, (W.map (IsLocalRing.residue R)).toAffine.Equation
        (IsLocalRing.residue R (xs i)) (IsLocalRing.residue R (ys i)) ∧
      ¬ (W.map (IsLocalRing.residue R)).toAffine.Nonsingular
        (IsLocalRing.residue R (xs i)) (IsLocalRing.residue R (ys i)) := by
  let f := IsLocalRing.residue R
  letI : (W.map f).IsShortNF := by
    constructor <;> simp [WeierstrassCurve.map, W.a₁_of_isShortNF,
      W.a₂_of_isShortNF, W.a₃_of_isShortNF]
  have h2f : (2 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h2.map f).ne_zero
  have h3f : (3 : IsLocalRing.ResidueField R) ≠ 0 := by
    simpa only [map_natCast] using! (h3.map f).ne_zero
  have hd : (W.map f).Δ = 0 := by
    rw [WeierstrassCurve.map_Δ]
    by_contra hn
    exact hΔ ((IsLocalRing.residue_ne_zero_iff_isUnit W.Δ).mp hn)
  have hcf : (W.map f).c₄ ≠ 0 := by
    rw [WeierstrassCurve.map_c₄]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit W.c₄).mpr hc
  have hf3 : f (3 : R) = (3 : IsLocalRing.ResidueField R) := map_natCast f 3
  have hsF : (W.map f).Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (f (xs i))) := by
    have hm := congrArg (Polynomial.map f) hs
    simpa only [WeierstrassCurve.map_Ψ₃, Polynomial.map_mul,
      Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      hf3] using hm
  have heF : ∀ i, (W.map f).toAffine.Equation (f (xs i)) (f (ys i)) := by
    intro i
    have hm := congrArg f ((Affine.equation_iff (xs i) (ys i)).mp (he i))
    apply (Affine.equation_iff _ _).mpr
    simpa only [map_add, map_mul, map_pow, WeierstrassCurve.map] using! hm
  obtain ⟨i, hi⟩ := exists_singular_listed_point (W.map f) h2f h3f hd hcf
    (fun i => f (xs i)) (fun i => f (ys i)) hsF heF
  exact ⟨i, heF i, hi⟩

end VasiuICM.SplitThreeDivisionSingularPointSelection
#print axioms VasiuICM.SplitThreeDivisionSingularPointSelection.exists_singular_residue_listed_point
