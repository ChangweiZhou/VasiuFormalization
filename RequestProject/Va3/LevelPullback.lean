import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Every level of a subgroup is the pull-back of a level

Used for Va3, Lemma 6.2.3 (`Va2.tex` l. 4710), after the reduction to an injective map
`f : G₁ → G₂`: the finite-level models of `G₁` are taken at levels `K₁ = ϕ⁻¹(K₂)`, where
`ϕ : G₁(𝔸_f^{(p)}) → G₂(𝔸_f^{(p)})`. This file shows that every compact open subgroup `K₁` is of
that form, when `ϕ` is continuous and inducing and the compact open subgroups of `Γ₂` form a basis of
neighbourhoods of `1`. So no quotient by a finite group is needed for these levels.

Proof: choose a compact open `K ≤ Γ₂` with `ϕ⁻¹ K ⊆ K₁`; the intersection `N` of the conjugates of
`K` by `ϕ(K₁)` is a finite intersection (it depends only on the cosets of `K₁ ∩ ϕ⁻¹K`), hence open,
and `ϕ(K₁)` normalizes it. Then `K₂ = ϕ(K₁)·N` works.
-/

namespace VasiuICM.FiniteLevel.CompactOpenSubgroup

open Pointwise Topology

variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  [Group Γ₂] [TopologicalSpace Γ₂] [IsTopologicalGroup Γ₂]

/-- The conjugate of `K` by `ϕ x`. -/
def conjBy (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (x : Γ₁) : Subgroup Γ₂ :=
  K.map (MulAut.conj (ϕ x)).toMonoidHom

theorem mem_conjBy (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (x : Γ₁) (g : Γ₂) :
    g ∈ conjBy ϕ K x ↔ (ϕ x)⁻¹ * g * ϕ x ∈ K := by
  simp only [conjBy, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩

theorem conjBy_mul_of_mem (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (x h : Γ₁) (hh : ϕ h ∈ K) :
    conjBy ϕ K (x * h) = conjBy ϕ K x := by
  ext g
  rw [mem_conjBy, mem_conjBy, map_mul, mul_inv_rev]
  constructor
  · intro hg
    have := K.mul_mem (K.mul_mem hh hg) (K.inv_mem hh)
    simpa [mul_assoc] using this
  · intro hg
    have := K.mul_mem (K.mul_mem (K.inv_mem hh) hg) hh
    simpa [mul_assoc] using this

theorem isOpen_conjBy (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (hK : IsOpen (K : Set Γ₂)) (x : Γ₁) :
    IsOpen (conjBy ϕ K x : Set Γ₂) := by
  have : (conjBy ϕ K x : Set Γ₂) = (fun g => (ϕ x)⁻¹ * g * ϕ x) ⁻¹' (K : Set Γ₂) := by
    ext g; exact mem_conjBy ϕ K x g
  rw [this]
  exact hK.preimage (by fun_prop)

/-- The intersection of the conjugates of `K` by `ϕ(K₁)`. -/
def core (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (K₁ : Subgroup Γ₁) : Subgroup Γ₂ :=
  ⨅ x : K₁, conjBy ϕ K x

theorem mem_core (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (K₁ : Subgroup Γ₁) (g : Γ₂) :
    g ∈ core ϕ K K₁ ↔ ∀ x : K₁, g ∈ conjBy ϕ K x := Subgroup.mem_iInf

theorem core_le (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (K₁ : Subgroup Γ₁) : core ϕ K K₁ ≤ K := by
  intro g hg
  have := (mem_core ϕ K K₁ g).1 hg 1
  rw [mem_conjBy] at this
  simpa using this

theorem map_le_normalizer (ϕ : Γ₁ →* Γ₂) (K : Subgroup Γ₂) (K₁ : Subgroup Γ₁) :
    K₁.map ϕ ≤ Subgroup.normalizer (core ϕ K K₁ : Set Γ₂) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  intro g
  change g ∈ core ϕ K K₁ ↔ ϕ y * g * (ϕ y)⁻¹ ∈ core ϕ K K₁
  rw [mem_core, mem_core]
  constructor
  · intro hg x
    have := hg ⟨y⁻¹ * x, K₁.mul_mem (K₁.inv_mem hy) x.2⟩
    rw [mem_conjBy] at this ⊢
    simpa [mul_assoc, map_mul, map_inv] using this
  · intro hg x
    have := hg ⟨y * x, K₁.mul_mem hy x.2⟩
    rw [mem_conjBy] at this ⊢
    simpa [mul_assoc, map_mul, map_inv] using this

theorem isOpen_core (ϕ : Γ₁ →* Γ₂) (hϕ : Continuous ϕ) (K : Subgroup Γ₂)
    (hK : IsOpen (K : Set Γ₂)) (K₁ : Subgroup Γ₁) (hK₁c : IsCompact (K₁ : Set Γ₁))
    (_hK₁o : IsOpen (K₁ : Set Γ₁)) : IsOpen (core ϕ K K₁ : Set Γ₂) := by
  set H : Subgroup K₁ := (K.comap ϕ).subgroupOf K₁
  have hHo : IsOpen (H : Set K₁) :=
    Subgroup.subgroupOf_isOpen K₁ (K.comap ϕ) (hK.preimage hϕ)
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁c
  have : Finite (K₁ ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have heq : (core ϕ K K₁ : Set Γ₂) = ⋂ q : K₁ ⧸ H, (conjBy ϕ K (q.out : K₁) : Set Γ₂) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter]
    rw [mem_core]
    constructor
    · intro hg q; exact hg _
    · intro hg x
      have hx := hg (QuotientGroup.mk x)
      obtain ⟨h, hh⟩ : ∃ h : H, (QuotientGroup.mk x : K₁ ⧸ H).out = x * h := by
        have := QuotientGroup.mk_out_eq_mul H x
        exact this
      rw [hh, Subgroup.coe_mul, conjBy_mul_of_mem ϕ K _ _ (by
        have := h.2
        rwa [Subgroup.mem_subgroupOf, Subgroup.mem_comap] at this)] at hx
      exact hx
  rw [heq]
  exact isOpen_iInter_of_finite fun q => isOpen_conjBy ϕ K hK _

/-- **Every compact open subgroup of `Γ₁` is the pull-back of one of `Γ₂`.** -/
theorem exists_comap_eq (ϕ : Γ₁ →* Γ₂) (hϕ : Continuous ϕ) (hind : Topology.IsInducing ϕ)
    (hbasis : ∀ s ∈ 𝓝 (1 : Γ₂), ∃ K : CompactOpenSubgroup Γ₂, (K : Set Γ₂) ⊆ s)
    (K₁ : CompactOpenSubgroup Γ₁) :
    ∃ K₂ : CompactOpenSubgroup Γ₂, K₂.toSubgroup.comap ϕ = K₁.toSubgroup := by
  obtain ⟨O, hO, hOK⟩ := hind.isOpen_iff.1 K₁.isOpen
  have h1O : (1 : Γ₂) ∈ O := by
    have : (1 : Γ₁) ∈ ϕ ⁻¹' O := by rw [hOK]; exact K₁.toSubgroup.one_mem
    simpa using this
  obtain ⟨K, hKO⟩ := hbasis O (hO.mem_nhds h1O)
  have hKK₁ : K.toSubgroup.comap ϕ ≤ K₁.toSubgroup := by
    intro x hx
    have : x ∈ ϕ ⁻¹' O := hKO hx
    rw [hOK] at this; exact this
  set N := core ϕ K.toSubgroup K₁.toSubgroup
  have hNo : IsOpen (N : Set Γ₂) :=
    isOpen_core ϕ hϕ K.toSubgroup K.isOpen K₁.toSubgroup K₁.isCompact K₁.isOpen
  have hNc : IsCompact (N : Set Γ₂) :=
    K.isCompact.of_isClosed_subset (N.isClosed_of_isOpen hNo) (core_le ϕ _ _)
  set K₂' : Subgroup Γ₂ := K₁.toSubgroup.map ϕ ⊔ N
  have hcoe : (K₂' : Set Γ₂) = ((K₁.toSubgroup.map ϕ : Subgroup Γ₂) : Set Γ₂) * (N : Set Γ₂) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ (map_le_normalizer ϕ _ _)
  refine ⟨⟨K₂', ?_, ?_⟩, ?_⟩
  · show IsCompact (K₂' : Set Γ₂)
    rw [hcoe, Subgroup.coe_map]
    exact (K₁.isCompact.image hϕ).mul hNc
  · show IsOpen (K₂' : Set Γ₂)
    exact Subgroup.isOpen_mono le_sup_right hNo
  · ext z
    simp only [Subgroup.mem_comap]
    constructor
    · intro hz
      have hz' : ϕ z ∈ (K₂' : Set Γ₂) := hz
      rw [hcoe] at hz'
      obtain ⟨_, ⟨x, hx, rfl⟩, n, hn, hxn⟩ := hz'
      have hn' : ϕ (x⁻¹ * z) ∈ K.toSubgroup := by
        rw [map_mul, map_inv, ← hxn]
        simpa using core_le ϕ _ _ hn
      have := hKK₁ hn'
      simpa using K₁.toSubgroup.mul_mem hx this
    · intro hz
      exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem ϕ hz)

end VasiuICM.FiniteLevel.CompactOpenSubgroup
