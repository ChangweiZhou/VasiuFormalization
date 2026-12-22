import RequestProject.Conditional.AE3AUTssSpecialFibre

/-!
# P2 represented special-fibre carrier regression

The witness uses actual affine groups and closed subgroups.  It checks the
derived closed-immersion facts without instantiating the still-external torus,
root, or fibrewise comparison theorems.
-/

namespace Moonenv.P2SpecialFibreRegression

open VasiuICM

noncomputable def trivialAffineData : AE3AUTssSpecialFibreAffineData where
  Base := ℚ
  commRingBase := inferInstance
  Ambient := AffineGroupHopf.trivial ℚ
  H₁ := AffineGroupHopf.ClosedSubgroup.trivialSubgroup (AffineGroupHopf.trivial ℚ)
  H₂ := AffineGroupHopf.ClosedSubgroup.trivialSubgroup (AffineGroupHopf.trivial ℚ)
  AUTss :=
    (AffineGroupHopf.ClosedSubgroup.trivialSubgroup (AffineGroupHopf.trivial ℚ)).toAffineGroup
  toAUTss₁ := AffineGroupHopf.Hom.id _
  toAUTss₂ := AffineGroupHopf.Hom.id _

theorem first_embedding_is_closed :
    trivialAffineData.embedding₁.IsClosedImmersion :=
  trivialAffineData.embedding₁_isClosedImmersion

theorem second_embedding_is_closed :
    trivialAffineData.embedding₂.IsClosedImmersion :=
  trivialAffineData.embedding₂_isClosedImmersion

theorem identity_central_isogeny_has_actual_finite_kernel :
    ActualCentralIsogeny (MonoidHom.id PUnit) := by
  refine ⟨?_, Function.surjective_id, ?_⟩
  · intro x hx
    simp [Subgroup.mem_center_iff]
  · simpa using! (Set.finite_univ : Set.Finite (Set.univ : Set PUnit))

end Moonenv.P2SpecialFibreRegression
