import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Concrete.ReductiveGroupScheme

/-!
# R0 represented-group predicate regression

The two previously caller-selected group predicates are now actual coordinate
and reductivity predicates.  This fixture records both positive and negative
witnesses so the dependency graph does not regress to a universally true
boundary.
-/

namespace VasiuICM

theorem represented_group_predicates_have_positive_and_negative_witnesses :
    AffineGroupHopf.IsReductive
        (AffineGroupHopf.multiplicativeGroup ℚ) ∧
      (AffineGroupHopf.powerMap ℚ 1).IsFppfSurjective ∧
      ¬ AffineGroupHopf.IsReductive
        (AdditiveGroupCoordinate.affineGroup ℚ) ∧
      ¬ ((AffineGroupHopf.mu ℚ ⟨2, by decide⟩).inclusion).IsFppfSurjective := by
  refine ⟨multiplicativeGroup_isReductive ℚ, ?_, ?_, ?_⟩
  · exact AffineGroupHopf.multiplicativeGroup_power_isFppfSurjective ℚ 1
      (by decide)
  · exact not_isReductive_additiveGroup ℚ
  · exact AffineGroupHopf.not_isFppfSurjective_mu_inclusion
      ⟨2, by decide⟩ (by decide)

end VasiuICM
