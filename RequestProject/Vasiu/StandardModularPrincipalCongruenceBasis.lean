import RequestProject.Vasiu.StandardModularPrimeToPCompactOpenLevels
import RequestProject.Vasiu.StandardModularAwayFromPNeighbourhoodBasis

/-!
# Principal congruence levels are a neighbourhood basis

For the actual adjoint modular group over the away-from-p adeles, the compact
principal levels have trivial intersection and are directed downwards by
divisibility. Compactness then makes them a neighbourhood basis at the identity.
This supplies the cofinal principal subsystem needed for the full level limit
in Va3, section 2.1 and Definition 3.2.3(2).

The proof uses the faithful closed immersion into GL3 and the already proved
intersection of the additive congruence ideals. It does not presuppose an
integral model, its Hecke action, or its finite-level quotients.
-/

noncomputable section

namespace VasiuICM.StandardModularPrincipalCongruenceBasis

open StandardModularPrimeToPCompactOpenLevels StandardModularHeckePrimeToPModel
open AwayFromPNeighbourhoodBasis GeneralLinearCoordinate

/-- The faithful adjoint representation separates points by principal levels. -/
theorem principalLevel_intersection_eq_one (p : ℕ) (hp : p.Prime)
    {g : primeToPGroup p hp}
    (hg : ∀ c : ModularPrincipalLevelIndex p,
      g ∈ (modularPrimeToPPrincipalLevel p hp c).toSubgroup) : g = 1 := by
  apply GL2AdjointIntegralLevel.adjointImageInclusion_isClosedImmersion.pointsMap_injective
  apply (affineGroupPointsMulEquiv (Fin 3) ℚ).injective
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hz := awayFromPIntegralMultiple_iInter_eq_zero p hp
    (x := ((affineGroupPointsMulEquiv (Fin 3) ℚ
      (AffineGroupHopf.Hom.pointsMap GL2Adjoint.adjointImageInclusion g)).val i j -
        if i = j then 1 else 0))
  have hzero : ((affineGroupPointsMulEquiv (Fin 3) ℚ
      (AffineGroupHopf.Hom.pointsMap GL2Adjoint.adjointImageInclusion g)).val i j -
        if i = j then 1 else 0) = 0 := by
    apply hz
    intro N hN hpN
    have hNp : Nat.Coprime N p := (hp.coprime_iff_not_dvd.mpr hpN).symm
    have hc : 3 ≤ N * (p + 1) := by
      have := hp.two_le
      have : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      nlinarith
    let c : ModularPrincipalLevelIndex p :=
      ⟨N * (p + 1), hc, hNp.mul_left (by simp)⟩
    have hh := hg c
    change _ ∧ generalLinearThreeAwayFromPMatrixPrincipalCongruent p hp c.1 _ at hh
    exact awayFromPIntegralMultiple_of_dvd (show N ∣ c.1 from ⟨p + 1, rfl⟩)
      (hh.2 i j)
  simpa using! sub_eq_zero.mp hzero

/-- Every identity neighbourhood contains an actual principal congruence level. -/
theorem principalLevelsNhdsBasis (p : ℕ) (hp : p.Prime) :
    ∀ U ∈ nhds (1 : primeToPGroup p hp),
      ∃ c : ModularPrincipalLevelIndex p,
        ((modularPrimeToPPrincipalLevel p hp c).toSubgroup : Set (primeToPGroup p hp)) ⊆ U := by
  classical
  letI := primeToPGroup_isTopologicalGroup p hp
  intro U hU
  obtain ⟨V, hVU, hVopen, hV1⟩ := mem_nhds_iff.mp hU
  by_contra hcon
  push_neg at hcon
  have hnonempty : ∀ c : ModularPrincipalLevelIndex p,
      (((modularPrimeToPPrincipalLevel p hp c).toSubgroup : Set (primeToPGroup p hp)) \ V).Nonempty := by
    intro c
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at he
    exact hcon c (he.trans hVU)
  let t : ModularPrincipalLevelIndex p → Set (primeToPGroup p hp) :=
    fun c => ((modularPrimeToPPrincipalLevel p hp c).toSubgroup : Set (primeToPGroup p hp)) \ V
  have hclosed : ∀ c, IsClosed (t c) := fun c =>
    ((modularPrimeToPPrincipalLevel p hp c).toSubgroup.isClosed_of_isOpen
      (modularPrimeToPPrincipalLevel p hp c).isOpen').sdiff hVopen
  have hcompact : ∀ c, IsCompact (t c) := fun c =>
    (modularPrimeToPPrincipalLevel p hp c).isCompact'.of_isClosed_subset
      (hclosed c) Set.diff_subset
  haveI : Nonempty (ModularPrincipalLevelIndex p) :=
    ⟨⟨p + 1, by have := hp.two_le; omega, by simp⟩⟩
  have hdirected : Directed (fun a b => a ⊇ b) t := by
    intro c d
    let e : ModularPrincipalLevelIndex p :=
      ⟨c.1 * d.1, by have := c.2.1; have := d.2.1; nlinarith,
        c.2.2.mul_left d.2.2⟩
    refine ⟨e, ?_, ?_⟩
    · exact Set.diff_subset_diff_left
        (modularPrimeToPPrincipalLevel_antitone p hp (show c.1 ∣ e.1 from ⟨d.1, rfl⟩))
    · exact Set.diff_subset_diff_left
        (modularPrimeToPPrincipalLevel_antitone p hp
          (show d.1 ∣ e.1 from ⟨c.1, Nat.mul_comm _ _⟩))
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    t hdirected hnonempty hcompact hclosed
  rw [Set.mem_iInter] at hg
  have hgone : g = 1 := principalLevel_intersection_eq_one p hp (fun c => (hg c).1)
  exact (hg (Classical.choice inferInstance)).2 (hgone ▸ hV1)

end VasiuICM.StandardModularPrincipalCongruenceBasis
