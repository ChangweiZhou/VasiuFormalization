import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-! A geometric input extracted from native good reduction. This does not
prove good reduction from torsion or Tate-module hypotheses. -/
namespace VasiuICM
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W]
  [WeierstrassCurve.HasGoodReduction R W]

theorem nativeGoodReduction_integralModel_isElliptic :
    (WeierstrassCurve.integralModel R W).IsElliptic := by
  have hred : (W.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp inferInstance
  have hu := (W.reduction R).isElliptic_iff.mp hred
  have hn : IsLocalRing.residue R (WeierstrassCurve.integralModel R W).Δ ≠ 0 := by
    simpa only [WeierstrassCurve.reduction, WeierstrassCurve.map_Δ,
      isUnit_iff_ne_zero] using hu
  exact (WeierstrassCurve.integralModel R W).isElliptic_iff.mpr
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)

#print axioms nativeGoodReduction_integralModel_isElliptic
end VasiuICM
