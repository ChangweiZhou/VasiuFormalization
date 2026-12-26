import RequestProject.Va3.LevelPullback

/-!
# Small levels pulling back to a given level (step L6d of [De1, 1.15] / Va3 3.2.14)

For `ϕ : Γ₁ → Γ₂` continuous and inducing, with compact open subgroups of `Γ₂` a basis at `1` and
`Γ₂` Hausdorff: given compact open `K₁ ≤ Γ₁` and `K₀ ≤ Γ₂` with `ϕ⁻¹ K₀ = K₁`, every `a ∉ ϕ(K₁)`
is avoided by some compact open `K₂ ≤ K₀` with `ϕ⁻¹ K₂ = K₁`. Hence the levels `K₂ ≤ K₀` with
`ϕ⁻¹ K₂ = K₁` form a nonempty directed family with intersection `ϕ(K₁)`, which is the family to
which `DoubleCoset.exists_relating_of_forall` applies.
-/

namespace VasiuICM.FiniteLevel.CompactOpenSubgroup

open Pointwise Topology

variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]

theorem exists_comap_eq_not_mem [T2Space Γ₂] (ϕ : Γ₁ →* Γ₂) (hϕ : Continuous ϕ)
    (hbasis : ∀ s ∈ 𝓝 (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ₂)
    (h₀ : K₀.toSubgroup.comap ϕ = K₁.toSubgroup) {a : Γ₂} (ha : a ∉ K₁.toSubgroup.map ϕ) :
    ∃ K₂ : CompactOpenSubgroup Γ₂, K₂.toSubgroup ≤ K₀.toSubgroup ∧
      K₂.toSubgroup.comap ϕ = K₁.toSubgroup ∧ a ∉ K₂.toSubgroup := by
  set C : Set Γ₂ := ϕ '' (K₁ : Set Γ₁)
  have hC : IsCompact C := K₁.isCompact.image hϕ
  set S : Set Γ₂ := (fun c => c⁻¹ * a) '' C
  have hS : IsCompact S := hC.image (by fun_prop)
  have h1S : (1 : Γ₂) ∉ S := by
    rintro ⟨c, ⟨x, hx, rfl⟩, hxa⟩
    apply ha
    have : a = ϕ x := by
      have := congrArg (ϕ x * ·) hxa
      simpa using this
    exact this ▸ Subgroup.mem_map_of_mem ϕ hx
  obtain ⟨W, hW⟩ := hbasis Sᶜ (hS.isClosed.isOpen_compl.mem_nhds h1S)
  set N := core ϕ W.toSubgroup K₁.toSubgroup
  have hNo : IsOpen (N : Set Γ₂) :=
    isOpen_core ϕ hϕ W.toSubgroup W.isOpen K₁.toSubgroup K₁.isCompact K₁.isOpen
  set M : Subgroup Γ₂ := K₁.toSubgroup.map ϕ ⊔ N
  have hMo : IsOpen (M : Set Γ₂) := Subgroup.isOpen_mono le_sup_right hNo
  have hcoe : (M : Set Γ₂) = ((K₁.toSubgroup.map ϕ : Subgroup Γ₂) : Set Γ₂) * (N : Set Γ₂) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ (map_le_normalizer ϕ _ _)
  have hK₁M : K₁.toSubgroup.map ϕ ≤ M := le_sup_left
  let K₂ : CompactOpenSubgroup Γ₂ :=
    { toSubgroup := K₀.toSubgroup ⊓ M
      isCompact' := K₀.isCompact.inter_right (M.isClosed_of_isOpen hMo)
      isOpen' := K₀.isOpen.inter hMo }
  refine ⟨K₂, _root_.inf_le_left, ?_, ?_⟩
  · apply le_antisymm
    · exact (Subgroup.comap_mono (_root_.inf_le_left : K₀.toSubgroup ⊓ M ≤ K₀.toSubgroup)).trans h₀.le
    · intro x hx
      refine ⟨?_, hK₁M (Subgroup.mem_map_of_mem ϕ hx)⟩
      have : x ∈ K₀.toSubgroup.comap ϕ := h₀ ▸ hx
      exact this
  · rintro ⟨-, haM⟩
    have haM' : a ∈ (M : Set Γ₂) := haM
    rw [hcoe] at haM'
    obtain ⟨_, ⟨x, hx, rfl⟩, n, hn, hxn⟩ := haM'
    have hnW : n ∈ (W : Set Γ₂) := core_le ϕ _ _ hn
    apply hW hnW
    refine ⟨ϕ x, ⟨x, hx, rfl⟩, ?_⟩
    simp only
    rw [← hxn]; group

/-- The levels below `K₀` pulling back to `K₁`. -/
def PullbackLevels (ϕ : Γ₁ →* Γ₂) (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ₂) :
    Type _ :=
  {K₂ : CompactOpenSubgroup Γ₂ // K₂.toSubgroup ≤ K₀.toSubgroup ∧
    K₂.toSubgroup.comap ϕ = K₁.toSubgroup}

theorem pullbackLevels_directed (ϕ : Γ₁ →* Γ₂) (K₁ : CompactOpenSubgroup Γ₁)
    (K₀ : CompactOpenSubgroup Γ₂) :
    Directed (· ≥ ·) (fun K : PullbackLevels ϕ K₁ K₀ => K.1.toSubgroup) := by
  intro K K'
  refine ⟨⟨K.1.inf K'.1, (inf_le_left K.1 K'.1).trans K.2.1, ?_⟩, inf_le_left K.1 K'.1,
    inf_le_right K.1 K'.1⟩
  change (K.1.toSubgroup ⊓ K'.1.toSubgroup).comap ϕ = K₁.toSubgroup
  rw [Subgroup.comap_inf, K.2.2, K'.2.2, inf_idem]

theorem iInf_pullbackLevels [T2Space Γ₂] (ϕ : Γ₁ →* Γ₂) (hϕ : Continuous ϕ)
    (hbasis : ∀ s ∈ 𝓝 (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ₂)
    (h₀ : K₀.toSubgroup.comap ϕ = K₁.toSubgroup) :
    (⨅ K : PullbackLevels ϕ K₁ K₀, K.1.toSubgroup) = K₁.toSubgroup.map ϕ := by
  apply le_antisymm
  · intro a ha
    by_contra hna
    obtain ⟨K₂, hle, hcomap, haK⟩ := exists_comap_eq_not_mem ϕ hϕ hbasis K₁ K₀ h₀ hna
    exact haK ((Subgroup.mem_iInf.mp ha) ⟨K₂, hle, hcomap⟩)
  · refine le_iInf fun K => ?_
    rw [Subgroup.map_le_iff_le_comap, K.2.2]

end VasiuICM.FiniteLevel.CompactOpenSubgroup
