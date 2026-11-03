import RequestProject.Reuse.WittUnitFromLocalResidue
import RequestProject.Reuse.WittRestrictedComparisonMultiplierUnit
import RequestProject.Reuse.WittRestrictedQuotientReadbacks
import RequestProject.Reuse.WittLinearQuotientLocalIdeal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}
local notation "B" => wittFinTwoRestrictedSubring p k

def wittRestrictedResidue : B →+* k :=
  (wittLinearQuotientResidue p k).comp (wittRestrictedConstantCoeff p k)

theorem wittRestricted_isUnit_of_residue_ne_zero (w : B) (hw : wittRestrictedResidue p k w ≠ 0) : IsUnit w := by
  letI : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
  apply wittSectionRestrictedSubring_isUnit p Q k (wittLinearQuotientResidue p k)
    (wittFullCoefficientSection p k) (wittFullCoefficientSection_splitting p k)
  apply wittUnit_of_local_residue_ne_zero p Q k (wittLinearQuotientResidue p k)
  · rw [wittLinearQuotientResidue_kernel, wittLinearQuotient_maximalIdeal]
  · exact wittLinearQuotient_prime_regular p k
  · exact hw

theorem wittRestricted_isLocalRing : IsLocalRing B := by
  letI : Nontrivial B := (wittRestrictedResidue p k).domain_nontrivial
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b hab
  by_cases ha : wittRestrictedResidue p k a = 0
  · right
    apply wittRestricted_isUnit_of_residue_ne_zero p k
    have he := congrArg (wittRestrictedResidue p k) hab
    rw [map_add, map_one, ha, zero_add] at he
    rw [he]
    exact one_ne_zero
  · exact Or.inl (wittRestricted_isUnit_of_residue_ne_zero p k a ha)

end VasiuICM
