import RequestProject.Vasiu.GeometricDrinfeldBasisPowerLabels
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasis

/-! Actual triple lifts of a full N-basis, for 3 dividing N, form a full 3N-basis.
The lower three-kernel basis is derived from the original graph basis, and
finite étale geometry converts the explicit group calculation back to that
same graph-divisor definition. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K] [IsAlgClosed K]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
local notation "S" => Spec (CommRingCat.of K)

 theorem geometric_isDrinfeldBasis_of_triple_lifts
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (hdiv : 3 ∣ N)
    [Etale (G.torsion N).hom] [Etale (G.torsion 3).hom]
    [Etale (G.torsion (3*N)).hom] [IsFinite (G.torsion (3*N)).hom]
    (P Q A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver N (𝟙 S) P Q)
    (hAP : (schemeHomOverToOverHom A)^3 = schemeHomOverToOverHom P)
    (hBQ : (schemeHomOverToOverHom B)^3 = schemeHomOverToOverHom Q) :
    G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B := by
  have hA : (schemeHomOverToOverHom A)^(3*N) = 1 := by
    rw [pow_mul, hAP]
    exact (hb.generators_pow_eq_one G (𝟙 S) hN).1
  have hB : (schemeHomOverToOverHom B)^(3*N) = 1 := by
    rw [pow_mul, hBQ]
    exact (hb.generators_pow_eq_one G (𝟙 S) hN).2
  let L := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (N/3) P
  let M := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (N/3) Q
  have hlower : G.IsDrinfeldBasisOver 3 (𝟙 S) L M := hb.lower G hN hdiv
  have hL : schemeHomOverToOverHom L = (schemeHomOverToOverHom A)^N := by
    rw [show L = G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (N/3) P from rfl,
      G.toAnthropicRelativeGroupLaw_nsmul, ← hAP, ← pow_mul, Nat.mul_div_cancel' hdiv]
  have hM : schemeHomOverToOverHom M = (schemeHomOverToOverHom B)^N := by
    rw [show M = G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (N/3) Q from rfl,
      G.toAnthropicRelativeGroupLaw_nsmul, ← hBQ, ← pow_mul, Nat.mul_div_cancel' hdiv]
  apply G.geometricBasis_of_powerLabels (3*N) A B hA hB
  · apply ThreePowerLiftGroupArithmetic.upper_labels_injective N (by omega) _ _ hA hB
    · rw [hAP, hBQ]
      exact G.geometricBasis_powerLabels_injective P Q hb
    · rw [← hL, ← hM]
      exact G.geometricBasis_powerLabels_injective L M hlower
  · apply ThreePowerLiftGroupArithmetic.upper_labels_span N (by omega)
    · rw [hAP, hBQ]
      exact G.geometricBasis_powerLabels_span hN P Q hb
    · rw [← hL, ← hM]
      exact G.geometricBasis_powerLabels_span (by norm_num) L M hlower

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.geometric_isDrinfeldBasis_of_triple_lifts
