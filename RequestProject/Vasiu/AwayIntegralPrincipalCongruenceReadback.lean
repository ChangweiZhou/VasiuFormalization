import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel

/-! Exact principal congruence transports to the native integral inverse-pair
coordinates, including the inverse matrix, without choosing local scalars. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM.GeneralLinearTwoAwayFromPCompactness
variable {p : ℕ} {hp : p.Prime}

theorem integralRingHom_principal_lift (N : ℕ) (a : RationalAwayFromPIntegralProduct p)
    (h : awayFromPIntegralMultiple p hp N (integralRingHom (hell := hp) a)) :
    ∃ x : RationalAwayFromPIntegralProduct p, a = (N : RationalAwayFromPIntegralProduct p)*x := by
  obtain ⟨y,hy,he⟩ := h
  change y ∈ Set.range (rationalAwayFromPIntegralMap p hp) at hy
  obtain ⟨x,hx⟩ := hy
  refine ⟨x,integralRingHom_injective (hell := hp) ?_⟩
  rw [map_mul,map_natCast]
  change integralRingHom (hell := hp) a = (N : RationalAwayFromPAdeleRing p hp)*
    rationalAwayFromPIntegralMap p hp x
  rw [hx]
  exact he

theorem inversePair_principal_coordinates (N : ℕ) (z : InversePairs (ell := p))
    (h : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (inversePairMatrixUnit (hell := hp) z)) :
    (∀ i j : Fin 2, ∃ x : RationalAwayFromPIntegralProduct p,
      z.val.1 i j - (if i=j then 1 else 0) = (N : RationalAwayFromPIntegralProduct p)*x) ∧
    (∀ i j : Fin 2, ∃ x : RationalAwayFromPIntegralProduct p,
      z.val.2 i j - (if i=j then 1 else 0) = (N : RationalAwayFromPIntegralProduct p)*x) := by
  have hinv := generalLinearTwoAwayFromPMatrixPrincipalCongruent_inv
    (inversePairMatrixUnit_mem (hell := hp) z) h
  constructor
  · intro i j
    apply integralRingHom_principal_lift (hp := hp)
    have hh := h i j
    change awayFromPIntegralMultiple p hp N
      (integralRingHom (hell := hp) (z.val.1 i j) - (if i=j then 1 else 0)) at hh
    simpa only [map_sub,apply_ite,map_one,map_zero] using! hh
  · intro i j
    apply integralRingHom_principal_lift (hp := hp)
    have hh := hinv i j
    change awayFromPIntegralMultiple p hp N
      (integralRingHom (hell := hp) (z.val.2 i j) - (if i=j then 1 else 0)) at hh
    simpa only [map_sub,apply_ite,map_one,map_zero] using! hh

end VasiuICM.GeneralLinearTwoAwayFromPCompactness
#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.integralRingHom_principal_lift
#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.inversePair_principal_coordinates
