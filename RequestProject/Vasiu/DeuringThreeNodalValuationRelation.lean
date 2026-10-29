import RequestProject.Vasiu.DeuringThreeNodalCoefficientUnits
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! Exact native valuation relation for the explicit integral Deuring formulas
in the singular-parameter nodal branch. No quotient or repeated tower is supplied. -/
namespace VasiuICM.DeuringThreeCandidate
open IsDedekindDomain.HeightOneSpectrum
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem nodal_native_valuation_relation (a b : R)
    (hb : b ∈ IsLocalRing.maximalIdeal R)
    (hc : IsUnit (sourceCurve a b).c₄) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K (sourceCurve a b).Δ) =
      (valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K (targetCurve a b).Δ)) ^ 3 := by
  let p := IsDiscreteValuationRing.maximalIdeal R
  have hu := (nodal_coefficient_units a b hb hc).2.1
  have hv : valuation K p (algebraMap R K (a ^ 3 - 27 * b)) = 1 := by
    rw [valuation_of_algebraMap, intValuation_eq_one_iff]
    intro hm
    exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm hu)
  change valuation K p (algebraMap R K (sourceCurve a b).Δ) =
    (valuation K p (algebraMap R K (targetCurve a b).Δ)) ^ 3
  rw [source_discriminant, target_discriminant]
  simp only [map_mul, map_pow, hv, one_pow, mul_one]

#print axioms nodal_native_valuation_relation
end VasiuICM.DeuringThreeCandidate
