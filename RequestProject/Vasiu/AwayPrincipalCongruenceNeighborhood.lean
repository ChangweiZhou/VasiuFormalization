import RequestProject.Vasiu.AwayIntegralInversePairNeighborhood
import RequestProject.Vasiu.AwayIntegralPrincipalCongruenceReadback

/-! The ACTUAL represented prime-to-p GL2 principal congruence subgroups are
cofinal among identity neighborhoods. No change to its evaluation topology. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter
open scoped Topology
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)
local instance : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

theorem awayPrincipalLevel_exists_subset_nhds_one
    (U : Set (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hU : U ∈ 𝓝 1) :
    ∃ N : ℕ, N ≠ 0 ∧ Nat.Coprime N p ∧
      (generalLinearTwoAwayFromPPrincipalLevel p hp N : Set _) ⊆ U := by
  obtain ⟨N,hN,hcop,hbound⟩ := inversePair_exists_principal_neighborhood p hp U hU
  refine ⟨N,hN,hcop,?_⟩
  intro g hg
  change generalLinearTwoAwayFromPMatrixIntegral
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ) g) ∧
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ) g) at hg
  obtain ⟨z,hz⟩ := inversePairMatrixUnit_surjective
    ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ) g) hg.1
  have hc : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (inversePairMatrixUnit (hell := hp) z) := by rw [hz]; exact hg.2
  have hcoords := inversePair_principal_coordinates N z hc
  have hzg : inversePairPoint (hell := hp) z = g := by
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
    change (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ)
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
        (inversePairMatrixUnit (hell := hp) z)) = _
    rw [MulEquiv.apply_symm_apply]
    exact hz
  exact hzg ▸ hbound z hcoords.1 hcoords.2

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevel_exists_subset_nhds_one
