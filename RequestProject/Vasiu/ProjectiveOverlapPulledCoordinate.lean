import RequestProject.Vasiu.TargetOverlapDifferentialGenerators

/-! Restriction of the SAME pulled-back coordinate is its literal overlap
pullback. The inverse is the actual other-chart coordinate, not a choice. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

theorem pulledCoordinate_restrict_overlap (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) :
    X.presheaf.map (homOfLE (g.preimage_mono
      (show targetOverlap K ≤ U₀ K from inf_le_left))).op
        (chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X) =
      g.app (targetOverlap K) (overlapX K) := by
  exact (ConcreteCategory.congr_hom
    (g.naturality (homOfLE (show targetOverlap K ≤ U₀ K from inf_le_left)).op)
      (chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 Polynomial.X)).symm

theorem pulledCoordinate_overlap_inverse_power (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) (n : ℕ) :
    g.app (targetOverlap K) ((overlapY K)^n) *
      (X.presheaf.map (homOfLE (g.preimage_mono
        (show targetOverlap K ≤ U₀ K from inf_le_left))).op
          (chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X))^n = 1 := by
  rw [pulledCoordinate_restrict_overlap]
  let φ := (g.app (targetOverlap K)).hom
  have h : (overlapY K * overlapX K)^n = 1 := by
    rw [overlapY_mul_overlapX, one_pow]
  have hm := congrArg φ h
  simpa only [mul_pow, map_mul, map_pow, map_one] using! hm

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.pulledCoordinate_restrict_overlap
#print axioms VasiuICM.ProjectiveLine.pulledCoordinate_overlap_inverse_power
