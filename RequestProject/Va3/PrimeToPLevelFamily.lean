import RequestProject.Va3.LevelPullbackFamily
import RequestProject.Va3.LevelPullback

/-!
# The prime-to-`p` family of target levels (for Va3 3.2.14 at prime-to-`p` levels)

For a continuous inducing homomorphism `ϕ : Γ₁ → Γ₂` of the prime-to-`p` groups
(`Γᵢ = Gᵢ(𝔸_f^p)`) and compact open `K₁ ⊆ Γ₁`, `K₀ ⊆ Γ₂` with `ϕ(K₁) ⊆ K₀`, the compact open
`K₂ ⊆ K₀` with `ϕ⁻¹ K₂ = K₁` form a nonempty directed family with intersection `ϕ(K₁)`. With a fixed
`p`-part `H_{2,p}` with `f⁻¹(H_{2,p}) = H_{1,p}` these give the full levels `H_{2,p} × K₂` used by the
full model. Same proof as `exists_levelFamily`, for abstract groups.
-/

namespace VasiuICM.Va3

open Topology FiniteLevel

theorem exists_primeToPLevelFamily {Γ₁ Γ₂ : Type} [Group Γ₁] [TopologicalSpace Γ₁]
    [IsTopologicalGroup Γ₁] [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂] [T2Space Γ₂]
    (ϕ : Γ₁ →* Γ₂) (hϕ : Continuous ϕ) (hind : IsInducing ϕ)
    (hbasis : ∀ s ∈ 𝓝 (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ₂)
    (hmaps : K₁.toSubgroup.map ϕ ≤ K₀.toSubgroup) :
    ∃ (ι : Type) (_ : Preorder ι) (_ : Nonempty ι) (𝒦 : ι → CompactOpenSubgroup Γ₂),
      (∀ {i j : ι}, i ≤ j → (𝒦 i).toSubgroup ≤ (𝒦 j).toSubgroup) ∧
      (∀ i j : ι, ∃ k, k ≤ i ∧ k ≤ j) ∧
      (∀ i, (𝒦 i).toSubgroup.comap ϕ = K₁.toSubgroup) ∧
      (⨅ i, (𝒦 i).toSubgroup) = K₁.toSubgroup.map ϕ ∧
      (∀ i, (𝒦 i).toSubgroup ≤ K₀.toSubgroup) := by
  obtain ⟨K, hK⟩ := CompactOpenSubgroup.exists_comap_eq ϕ hϕ hind hbasis K₁
  set M := K.inf K₀
  have hM : M.toSubgroup.comap ϕ = K₁.toSubgroup := by
    change (K.toSubgroup ⊓ K₀.toSubgroup).comap ϕ = K₁.toSubgroup
    rw [Subgroup.comap_inf, hK]
    exact inf_eq_left.mpr (Subgroup.map_le_iff_le_comap.mp hmaps)
  letI : Preorder (CompactOpenSubgroup.PullbackLevels ϕ K₁ M) :=
    Preorder.lift (fun K => K.1.toSubgroup)
  refine ⟨CompactOpenSubgroup.PullbackLevels ϕ K₁ M, inferInstance, ⟨⟨M, le_rfl, hM⟩⟩,
    fun K => K.1, fun h => h, ?_, fun i => i.2.2, ?_, ?_⟩
  · intro i j
    obtain ⟨k, hki, hkj⟩ := CompactOpenSubgroup.pullbackLevels_directed ϕ K₁ M i j
    exact ⟨k, hki, hkj⟩
  · exact CompactOpenSubgroup.iInf_pullbackLevels ϕ hϕ hbasis K₁ M hM
  · intro i
    exact i.2.1.trans (CompactOpenSubgroup.inf_le_right K K₀)

end VasiuICM.Va3
