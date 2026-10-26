import Mathlib.RingTheory.PowerSeries.Basic

/-! Reflect a unit through the actual coefficient ring equivalence.
The inverse power-series map is constructed coefficientwise. -/
namespace VasiuICM

theorem powerSeries_isUnit_of_map_equiv
    {B K : Type*} [CommRing B] [CommRing K]
    (β : B ≃+* K) (G : PowerSeries B)
    (hG : IsUnit (PowerSeries.map β.toRingHom G)) : IsUnit G := by
  have h := hG.map (PowerSeries.map β.symm.toRingHom)
  have he : PowerSeries.map β.symm.toRingHom
      (PowerSeries.map β.toRingHom G) = G := by
    ext n
    simp only [PowerSeries.coeff_map]
    exact β.symm_apply_apply _
  exact he ▸ h

end VasiuICM
#print axioms VasiuICM.powerSeries_isUnit_of_map_equiv

