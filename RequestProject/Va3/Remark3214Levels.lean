import RequestProject.Va3.LevelPullbackFamily
import RequestProject.Va3.AwayPointsCompactOpenBasis
import RequestProject.Foundations.FiniteAdeleLocallyCompact
import RequestProject.Foundations.FiniteAdeleTotallyDisconnected
import RequestProject.Concrete.RepresentedClosedImmersionTopology

/-!
# The family of target levels in Va3 3.2.14 ([De1, 1.15])

For a closed immersion `φ : G₁ → G₂` and compact open levels `H₁` of `G₁` and `K₀` of `G₂` with
`φ(H₁) ⊆ K₀`, the compact open levels `K ⊆ K₀` with `φ⁻¹ K = H₁` form a nonempty directed family
whose intersection is `φ(H₁)`. This uses that compact open subgroups of `G₂(𝔸_f)` form a basis at
`1` (van Dantzig, `AffineGroupHopf.Points.exists_compactOpenSubgroup_subset`) and that `φ` induces
the subspace topology on `𝔸_f`-points. Nothing here is assumed.
-/

namespace VasiuICM.Va3

open Topology FiniteLevel

/-- Compact open subgroups of `G(𝔸_f)` form a basis at `1`. -/
theorem exists_compactOpenSubgroup_subset_finiteAdele {G : AffineGroupHopf.{0, 0} ℚ}
    {s : Set (G.Points RationalFiniteAdeleRing)}
    (hs : s ∈ @nhds _ (AffineGroupHopf.Points.evaluationTopology G RationalFiniteAdeleRing) 1) :
    ∃ K : @CompactOpenSubgroup (G.Points RationalFiniteAdeleRing) _
        (AffineGroupHopf.Points.evaluationTopology G RationalFiniteAdeleRing),
      (K : Set _) ⊆ s := by
  haveI := locallyCompactSpace_finiteAdeleRing_rat
  haveI := t2Space_finiteAdeleRing_rat
  haveI : TotallyDisconnectedSpace RationalFiniteAdeleRing :=
    totallyDisconnectedSpace_finiteAdeleRing (R := ℤ) (K := ℚ)
  exact AffineGroupHopf.Points.exists_compactOpenSubgroup_subset G _ hs

/-- **The level family of [De1, 1.15].** -/
theorem exists_levelFamily {G₁ G₂ : AffineGroupHopf.{0, 0} ℚ} (φ : AffineGroupHopf.Hom G₁ G₂)
    (hφ : φ.IsClosedImmersion) (H₁ : FiniteAdelicLevel G₁) (hH₁ : H₁.IsCompactOpen)
    (K₀ : FiniteAdelicLevel G₂) (hK₀ : K₀.IsCompactOpen) (hmaps : H₁.MapsTo K₀ φ) :
    ∃ (ι : Type) (_ : Preorder ι) (_ : Nonempty ι) (𝒦 : ι → FiniteAdelicLevel G₂),
      (∀ {i j : ι}, i ≤ j → (𝒦 i).subgroup ≤ (𝒦 j).subgroup) ∧
      (∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) ∧
      (∀ i, H₁.MapsTo (𝒦 i) φ) ∧
      (⨅ i, (𝒦 i).subgroup) =
        H₁.subgroup.map (AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ) ∧
      (∀ i, (𝒦 i).IsCompactOpen ∧ (𝒦 i).subgroup ≤ K₀.subgroup) := by
  letI t₁ : TopologicalSpace (G₁.Points RationalFiniteAdeleRing) :=
    AffineGroupHopf.Points.evaluationTopology G₁ RationalFiniteAdeleRing
  letI t₂ : TopologicalSpace (G₂.Points RationalFiniteAdeleRing) :=
    AffineGroupHopf.Points.evaluationTopology G₂ RationalFiniteAdeleRing
  haveI := AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology G₁ RationalFiniteAdeleRing
  haveI := AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology G₂ RationalFiniteAdeleRing
  haveI := t2Space_finiteAdeleRing_rat
  haveI := AffineGroupHopf.Points.t2Space_evaluationTopology G₂ RationalFiniteAdeleRing
  set ϕ := AffineGroupHopf.Hom.pointsMap (A := RationalFiniteAdeleRing) φ
  have hcont : Continuous ϕ := AffineGroupHopf.Hom.pointsMap_continuous_evaluationTopology φ
  have hind : IsInducing ϕ := hφ.pointsMap_isInducing_evaluationTopology
  have hbasis : ∀ s ∈ 𝓝 (1 : G₂.Points RationalFiniteAdeleRing),
      ∃ K : CompactOpenSubgroup (G₂.Points RationalFiniteAdeleRing), (K : Set _) ⊆ s :=
    fun s hs => exists_compactOpenSubgroup_subset_finiteAdele hs
  let K₁ : CompactOpenSubgroup (G₁.Points RationalFiniteAdeleRing) :=
    { toSubgroup := H₁.subgroup, isCompact' := hH₁.1, isOpen' := hH₁.2 }
  let L₀ : CompactOpenSubgroup (G₂.Points RationalFiniteAdeleRing) :=
    { toSubgroup := K₀.subgroup, isCompact' := hK₀.1, isOpen' := hK₀.2 }
  obtain ⟨K, hK⟩ := CompactOpenSubgroup.exists_comap_eq ϕ hcont hind hbasis K₁
  set M := K.inf L₀
  have hM : M.toSubgroup.comap ϕ = K₁.toSubgroup := by
    change (K.toSubgroup ⊓ K₀.subgroup).comap ϕ = H₁.subgroup
    rw [Subgroup.comap_inf, hK]
    exact inf_eq_left.mpr (Subgroup.map_le_iff_le_comap.mp hmaps)
  letI : Preorder (CompactOpenSubgroup.PullbackLevels ϕ K₁ M) :=
    Preorder.lift (fun K => K.1.toSubgroup)
  refine ⟨CompactOpenSubgroup.PullbackLevels ϕ K₁ M, inferInstance, ⟨⟨M, le_rfl, hM⟩⟩,
    fun K => ⟨K.1.toSubgroup⟩, fun h => h, ?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨k, hki, hkj⟩ := CompactOpenSubgroup.pullbackLevels_directed ϕ K₁ M i j
    exact ⟨k, hki, hkj⟩
  · intro i
    change H₁.subgroup.map ϕ ≤ i.1.toSubgroup
    rw [Subgroup.map_le_iff_le_comap, i.2.2]
  · exact CompactOpenSubgroup.iInf_pullbackLevels ϕ hcont hbasis K₁ M hM
  · intro i
    refine ⟨⟨i.1.isCompact, i.1.isOpen⟩, i.2.1.trans ?_⟩
    exact CompactOpenSubgroup.inf_le_right K L₀

end VasiuICM.Va3
