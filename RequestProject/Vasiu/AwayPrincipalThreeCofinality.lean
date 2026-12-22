import RequestProject.Vasiu.AwayPrincipalCongruenceNeighborhood
import RequestProject.Vasiu.AwayPrincipalLevelDivisibility
import RequestProject.Conditional.FiniteLevelIntegralModels

/-! Actual principal levels divisible by three are cofinal in the actual open
subgroups of GL2(A_f^p), using its original represented evaluation topology.
No action, quotient scheme, or full-source conclusion is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter
open scoped Topology
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
local instance : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

theorem awayPrincipalThree_exists_le_openSubgroup (hthree : Nat.Coprime 3 p)
    (H : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hH : IsOpen (H : Set (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))) :
    ∃ c : ModularPrincipalLevelIndex p, 3 ∣ c.val ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp c.val ≤ H ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp c.val ≤
        generalLinearTwoAwayFromPPrincipalLevel p hp 3 := by
  obtain ⟨N,hN,hcop,hsub⟩ := awayPrincipalLevel_exists_subset_nhds_one p hp
    (H : Set (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) (hH.mem_nhds H.one_mem)
  have hcop' : Nat.Coprime (3*N) p := by
    exact Nat.coprime_mul_iff_left.mpr ⟨hthree,hcop⟩
  let c : ModularPrincipalLevelIndex p :=
    ⟨3*N,Nat.le_mul_of_pos_right 3 (Nat.pos_of_ne_zero hN),hcop'⟩
  refine ⟨c,dvd_mul_right 3 N,?_,?_⟩
  · exact (generalLinearTwoAwayFromPPrincipalLevel_antitone p hp (dvd_mul_left N 3)).trans hsub
  · exact generalLinearTwoAwayFromPPrincipalLevel_antitone p hp (dvd_mul_right 3 N)

theorem awayPrincipalThree_compactOpen_cofinal (hp5 : 5 ≤ p)
    (H : FiniteLevel.CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    ∃ c : ModularPrincipalLevelIndex p, 3 ∣ c.val ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp c.val ≤ H.toSubgroup ∧
      generalLinearTwoAwayFromPPrincipalLevel p hp c.val ≤
        generalLinearTwoAwayFromPPrincipalLevel p hp 3 :=
  awayPrincipalThree_exists_le_openSubgroup p hp (three_coprime_of_prime_five_le p hp hp5)
    H.toSubgroup H.isOpen'

end VasiuICM
#print axioms VasiuICM.awayPrincipalThree_exists_le_openSubgroup
#print axioms VasiuICM.awayPrincipalThree_compactOpen_cofinal
