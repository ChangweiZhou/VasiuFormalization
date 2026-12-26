import RequestProject.Conditional.FiniteLevelIntegralModels
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Open-and-closed embeddings pass to finite-level quotients

Source: Va3, Remark 3.2.15 (`Va2.tex` l. 2012–2016): if `𝓜` is an open closed subscheme of `𝓜₁`,
then for every compact open `H₀`, `𝓜/H₀` is an open closed subscheme of `𝓜₁/H₀`.

`quotientMap_isOpenImmersion` and `quotientMap_isClosedImmersion`: let `π : M → Q` and
`π₁ : M₁ → Q₁` be categorical quotients by `H` and `H₁` (`IsFiniteLevelQuotient`), with a map
`ϕ` of acting groups taking `H` onto `H₁`, `φ : M → M₁` an equivariant open and closed immersion, and `φ̄ : Q → Q₁` with `π ≫ φ̄ = φ ≫ π₁`. Then `φ̄` is
an open and closed immersion. Only the universal properties of the two quotients are used.

Proof: `M₁ = M ⊔ (M₁ ∖ φ(M))`, and the map `M₁ → Q ⨿ Q₁` given by `π` on `M` and `π₁` on the
complement is `H`-invariant, so it factors through `Q₁` as `ψ`. The preimage `V` of the first
summand is clopen in `Q₁`, `φ̄` lands in `V`, and `ψ|_V` is inverse to `φ̄ : Q → V` (the second
identity is checked by the uniqueness in the universal property of `Q₁`).
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

variable {Γ Γ₁ : Type v} [Group Γ] [Group Γ₁] {S S₁ M M₁ : Scheme.{u}} {f : M ⟶ S}
  {f₁ : M₁ ⟶ S₁} {ρ : HeckeAction Γ f} {ρ₁ : HeckeAction Γ₁ f₁} {H : Subgroup Γ}
  {H₁ : Subgroup Γ₁} {ϕ : Γ → Γ₁}
  {Q Q₁ : Scheme.{u}} {π : M ⟶ Q} {π₁ : M₁ ⟶ Q₁}

namespace QuotientClopen

variable (hπ : IsFiniteLevelQuotient ρ H π) (hπ₁ : IsFiniteLevelQuotient ρ₁ H₁ π₁)
  (φ : M ⟶ M₁) [IsOpenImmersion φ] [IsClosedImmersion φ]
  (hφ : ∀ γ ∈ H, (ρ γ).toHom ≫ φ = φ ≫ (ρ₁ (ϕ γ)).toHom)
  (hϕ : ∀ δ ∈ H₁, ∃ γ ∈ H, ϕ γ = δ)

/-- The complement of the image of `φ`, an open subscheme since the image is closed. -/
def compl : M₁.Opens :=
  ⟨(Set.range φ.base)ᶜ, φ.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem isCompl_opensRange_compl : IsCompl φ.opensRange (compl φ) := by
  constructor
  · rw [disjoint_iff]; ext x
    simp [compl, Scheme.Hom.opensRange]
  · rw [codisjoint_iff]; ext x
    simp only [compl, Scheme.Hom.opensRange, TopologicalSpace.Opens.coe_sup,
      TopologicalSpace.Opens.coe_mk, TopologicalSpace.Opens.coe_top]
    by_cases hx : x ∈ Set.range φ.base <;> simp_all

/-- `M₁` is the coproduct of `M` (via `φ`) and the complement. -/
def isColimit : IsColimit (BinaryCofan.mk φ (compl φ).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl φ (compl φ).ι
    (by simpa using isCompl_opensRange_compl φ)).some

include hφ hϕ in
theorem mem_range_of_mem_range {δ : Γ₁} (hδ : δ ∈ H₁) {x : M₁}
    (hx : x ∈ Set.range φ.base) : (ρ₁ δ).toHom.base x ∈ Set.range φ.base := by
  obtain ⟨γ, hγ, rfl⟩ := hϕ δ hδ
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(ρ γ).toHom.base y, ?_⟩
  rw [← Scheme.Hom.comp_apply, hφ γ hγ, Scheme.Hom.comp_apply]

include hφ hϕ in
theorem mem_compl_of_mem_compl {δ : Γ₁} (hδ : δ ∈ H₁) {x : M₁}
    (hx : x ∉ Set.range φ.base) : (ρ₁ δ).toHom.base x ∉ Set.range φ.base := by
  intro h
  apply hx
  have := mem_range_of_mem_range φ hφ hϕ (H₁.inv_mem hδ) h
  rw [map_inv, ← Scheme.Hom.comp_apply, AutOver.toHom_hom_inv] at this
  simpa using this

/-- The action of `γ ∈ H` restricted to the complement. -/
def complAction {δ : Γ₁} (hδ : δ ∈ H₁) : (compl φ : Scheme) ⟶ (compl φ : Scheme) :=
  IsOpenImmersion.lift (compl φ).ι ((compl φ).ι ≫ (ρ₁ δ).toHom) (by
    rintro _ ⟨z, rfl⟩
    have hz : (compl φ).ι z ∈ ((compl φ : M₁.Opens) : Set M₁) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    exact mem_compl_of_mem_compl φ hφ hϕ hδ hz)

theorem complAction_ι {δ : Γ₁} (hδ : δ ∈ H₁) :
    complAction φ hφ hϕ hδ ≫ (compl φ).ι = (compl φ).ι ≫ (ρ₁ δ).toHom :=
  IsOpenImmersion.lift_fac _ _ _

/-- The `H`-invariant map `M₁ → Q ⨿ Q₁`. -/
def splitMap (π : M ⟶ Q) (π₁ : M₁ ⟶ Q₁) : M₁ ⟶ Q ⨿ Q₁ :=
  (isColimit φ).desc (BinaryCofan.mk (π ≫ coprod.inl) ((compl φ).ι ≫ π₁ ≫ coprod.inr))

@[reassoc] theorem φ_splitMap (π : M ⟶ Q) (π₁ : M₁ ⟶ Q₁) :
    φ ≫ splitMap φ π π₁ = π ≫ coprod.inl :=
  (isColimit φ).fac _ ⟨.left⟩

@[reassoc] theorem ι_splitMap (π : M ⟶ Q) (π₁ : M₁ ⟶ Q₁) :
    (compl φ).ι ≫ splitMap φ π π₁ = (compl φ).ι ≫ π₁ ≫ coprod.inr :=
  (isColimit φ).fac _ ⟨.right⟩

include hπ hπ₁ hφ hϕ in
theorem splitMap_invariant : ∀ δ ∈ H₁,
    (ρ₁ δ).toHom ≫ splitMap φ π π₁ = splitMap φ π π₁ := by
  intro δ hδ
  apply BinaryCofan.IsColimit.hom_ext (isColimit φ)
  · change φ ≫ _ = φ ≫ _
    obtain ⟨γ, hγ, rfl⟩ := hϕ δ hδ
    rw [← Category.assoc, ← hφ γ hγ, Category.assoc, φ_splitMap, ← Category.assoc,
      hπ.invariant γ hγ]
  · change (compl φ).ι ≫ _ = (compl φ).ι ≫ _
    rw [← Category.assoc, ← complAction_ι φ hφ hϕ hδ, Category.assoc, ι_splitMap,
      ← Category.assoc (complAction φ hφ hϕ hδ), complAction_ι φ hφ hϕ hδ, Category.assoc,
      ← Category.assoc ((ρ₁ δ).toHom), hπ₁.invariant δ hδ]

/-- The factorization `Q₁ → Q ⨿ Q₁` of the invariant map. -/
def ψ : Q₁ ⟶ Q ⨿ Q₁ := hπ₁.desc (splitMap φ π π₁) (splitMap_invariant hπ hπ₁ φ hφ hϕ)

@[reassoc] theorem π₁_ψ : π₁ ≫ ψ hπ hπ₁ φ hφ hϕ = splitMap φ π π₁ := hπ₁.proj_desc _ _

/-- The clopen part of `Q₁` over the first summand. -/
def V : Q₁.Opens := ψ hπ hπ₁ φ hφ hϕ ⁻¹ᵁ (coprod.inl : Q ⟶ Q ⨿ Q₁).opensRange

/-- The complementary part. -/
def Vc : Q₁.Opens := ψ hπ hπ₁ φ hφ hϕ ⁻¹ᵁ (coprod.inr : Q₁ ⟶ Q ⨿ Q₁).opensRange

variable (φbar : Q ⟶ Q₁) (hbar : π ≫ φbar = φ ≫ π₁)

include hbar in
theorem φbar_ψ : φbar ≫ ψ hπ hπ₁ φ hφ hϕ = coprod.inl := by
  apply hπ.hom_ext
  rw [← Category.assoc, hbar, Category.assoc, π₁_ψ, φ_splitMap]

include hbar in
theorem range_φbar_le : Set.range φbar.base ⊆ (V hπ hπ₁ φ hφ hϕ : Set Q₁) := by
  rintro _ ⟨q, rfl⟩
  change ψ hπ hπ₁ φ hφ hϕ (φbar q) ∈ (coprod.inl : Q ⟶ Q ⨿ Q₁).opensRange
  rw [← Scheme.Hom.comp_apply, φbar_ψ hπ hπ₁ φ hφ hϕ φbar hbar]
  exact ⟨q, rfl⟩

/-- `φ̄` as a map into `V`. -/
def φbarV : Q ⟶ (V hπ hπ₁ φ hφ hϕ : Scheme) :=
  IsOpenImmersion.lift (V hπ hπ₁ φ hφ hϕ).ι φbar (by
    rw [Scheme.Opens.range_ι]; exact range_φbar_le hπ hπ₁ φ hφ hϕ φbar hbar)

@[reassoc] theorem φbarV_ι : φbarV hπ hπ₁ φ hφ hϕ φbar hbar ≫ (V hπ hπ₁ φ hφ hϕ).ι = φbar :=
  IsOpenImmersion.lift_fac _ _ _

/-- `ψ` restricted to `V`, as a map to `Q`. -/
def r : (V hπ hπ₁ φ hφ hϕ : Scheme) ⟶ Q :=
  IsOpenImmersion.lift (coprod.inl : Q ⟶ Q ⨿ Q₁) ((V hπ hπ₁ φ hφ hϕ).ι ≫ ψ hπ hπ₁ φ hφ hϕ) (by
    rintro _ ⟨z, rfl⟩
    have hz : (V hπ hπ₁ φ hφ hϕ).ι z ∈ ((V hπ hπ₁ φ hφ hϕ : Q₁.Opens) : Set Q₁) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
    exact hz)

@[reassoc] theorem r_inl : r hπ hπ₁ φ hφ hϕ ≫ coprod.inl = (V hπ hπ₁ φ hφ hϕ).ι ≫ ψ hπ hπ₁ φ hφ hϕ :=
  IsOpenImmersion.lift_fac _ _ _

theorem φbarV_r : φbarV hπ hπ₁ φ hφ hϕ φbar hbar ≫ r hπ hπ₁ φ hφ hϕ = 𝟙 Q := by
  rw [← cancel_mono (coprod.inl : Q ⟶ Q ⨿ Q₁), Category.assoc, r_inl, φbarV_ι_assoc,
    φbar_ψ hπ hπ₁ φ hφ hϕ φbar hbar, Category.id_comp]

theorem isCompl_V_Vc : IsCompl (V hπ hπ₁ φ hφ hϕ) (Vc hπ hπ₁ φ hφ hϕ) := by
  have h := isCompl_range_inl_inr Q Q₁
  constructor
  · rw [disjoint_iff]; ext x
    simp only [V, Vc, TopologicalSpace.Opens.coe_inf, Scheme.Hom.coe_preimage,
      Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false,
      iff_false]
    intro hx
    exact Set.disjoint_iff.mp h.disjoint ⟨hx.1, hx.2⟩
  · rw [codisjoint_iff]; ext x
    simp only [V, Vc, TopologicalSpace.Opens.coe_sup, Scheme.Hom.coe_preimage,
      Scheme.Hom.coe_opensRange, TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true,
      Set.mem_union, Set.mem_preimage]
    have hx : ψ hπ hπ₁ φ hφ hϕ x ∈ Set.range (coprod.inl : Q ⟶ Q ⨿ Q₁).base ∪
        Set.range (coprod.inr : Q₁ ⟶ Q ⨿ Q₁).base := by
      rw [h.codisjoint.eq_top]; trivial
    simpa [Set.mem_union] using hx

/-- `Q₁` is the coproduct of `V` and `Vc`. -/
def isColimitV : IsColimit (BinaryCofan.mk (V hπ hπ₁ φ hφ hϕ).ι (Vc hπ hπ₁ φ hφ hϕ).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _
    (by simpa using isCompl_V_Vc hπ hπ₁ φ hφ hϕ)).some

/-- `π₁` restricted to the complement of `φ(M)`, as a map into `Vc`. -/
def complToVc : (compl φ : Scheme) ⟶ (Vc hπ hπ₁ φ hφ hϕ : Scheme) :=
  IsOpenImmersion.lift (Vc hπ hπ₁ φ hφ hϕ).ι ((compl φ).ι ≫ π₁) (by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ψ hπ hπ₁ φ hφ hϕ (((compl φ).ι ≫ π₁) z) ∈ (coprod.inr : Q₁ ⟶ Q ⨿ Q₁).opensRange
    rw [← Scheme.Hom.comp_apply, Category.assoc, π₁_ψ, ι_splitMap]
    exact ⟨_, rfl⟩)

@[reassoc] theorem complToVc_ι :
    complToVc hπ hπ₁ φ hφ hϕ ≫ (Vc hπ hπ₁ φ hφ hϕ).ι = (compl φ).ι ≫ π₁ :=
  IsOpenImmersion.lift_fac _ _ _

/-- The endomorphism of `Q₁` that is `r ≫ φ̄` on `V` and the identity on `Vc`. -/
def e : Q₁ ⟶ Q₁ :=
  (isColimitV hπ hπ₁ φ hφ hϕ).desc
    (BinaryCofan.mk (r hπ hπ₁ φ hφ hϕ ≫ φbar) (Vc hπ hπ₁ φ hφ hϕ).ι)

@[reassoc] theorem V_e : (V hπ hπ₁ φ hφ hϕ).ι ≫ e hπ hπ₁ φ hφ hϕ φbar = r hπ hπ₁ φ hφ hϕ ≫ φbar :=
  (isColimitV hπ hπ₁ φ hφ hϕ).fac _ ⟨.left⟩

@[reassoc] theorem Vc_e : (Vc hπ hπ₁ φ hφ hϕ).ι ≫ e hπ hπ₁ φ hφ hϕ φbar = (Vc hπ hπ₁ φ hφ hϕ).ι :=
  (isColimitV hπ hπ₁ φ hφ hϕ).fac _ ⟨.right⟩

include hbar in
theorem e_eq_id : e hπ hπ₁ φ hφ hϕ φbar = 𝟙 Q₁ := by
  apply hπ₁.hom_ext
  apply BinaryCofan.IsColimit.hom_ext (isColimit φ)
  · change φ ≫ _ = φ ≫ _
    rw [Category.comp_id]
    conv_lhs => rw [← Category.assoc, ← hbar, ← φbarV_ι hπ hπ₁ φ hφ hϕ φbar hbar,
      Category.assoc, Category.assoc, V_e, ← Category.assoc (φbarV hπ hπ₁ φ hφ hϕ φbar hbar),
      φbarV_r hπ hπ₁ φ hφ hϕ φbar hbar, Category.id_comp]
    rw [φbarV_ι]; exact hbar
  · change (compl φ).ι ≫ _ = (compl φ).ι ≫ _
    rw [Category.comp_id, ← Category.assoc, ← complToVc_ι hπ hπ₁ φ hφ hϕ, Category.assoc, Vc_e]

theorem r_φbarV : r hπ hπ₁ φ hφ hϕ ≫ φbarV hπ hπ₁ φ hφ hϕ φbar hbar = 𝟙 _ := by
  rw [← cancel_mono (V hπ hπ₁ φ hφ hϕ).ι, Category.assoc, φbarV_ι, Category.id_comp, ← V_e,
    e_eq_id hπ hπ₁ φ hφ hϕ φbar hbar, Category.comp_id]

instance : IsIso (φbarV hπ hπ₁ φ hφ hϕ φbar hbar) :=
  ⟨⟨r hπ hπ₁ φ hφ hϕ, φbarV_r hπ hπ₁ φ hφ hϕ φbar hbar, r_φbarV hπ hπ₁ φ hφ hϕ φbar hbar⟩⟩

theorem isClosed_V : IsClosed (V hπ hπ₁ φ hφ hϕ : Set Q₁) := by
  have hr : IsClosed (Set.range (coprod.inl : Q ⟶ Q ⨿ Q₁).base) := by
    rw [(isCompl_range_inl_inr Q Q₁).eq_compl]
    exact (coprod.inr : Q₁ ⟶ Q ⨿ Q₁).isOpenEmbedding.isOpen_range.isClosed_compl
  exact hr.preimage (ψ hπ hπ₁ φ hφ hϕ).continuous

end QuotientClopen

open QuotientClopen in
/-- **Va3 3.2.15, finite level.** The induced map of categorical quotients is an open
immersion. -/
theorem quotientMap_isOpenImmersion (hπ : IsFiniteLevelQuotient ρ H π)
    (hπ₁ : IsFiniteLevelQuotient ρ₁ H₁ π₁) (φ : M ⟶ M₁) [IsOpenImmersion φ]
    [IsClosedImmersion φ] (hφ : ∀ γ ∈ H, (ρ γ).toHom ≫ φ = φ ≫ (ρ₁ (ϕ γ)).toHom)
    (hϕ : ∀ δ ∈ H₁, ∃ γ ∈ H, ϕ γ = δ)
    (φbar : Q ⟶ Q₁) (hbar : π ≫ φbar = φ ≫ π₁) : IsOpenImmersion φbar := by
  rw [← φbarV_ι hπ hπ₁ φ hφ hϕ φbar hbar]; infer_instance

open QuotientClopen in
/-- **Va3 3.2.15, finite level.** The induced map of categorical quotients is a closed
immersion. -/
theorem quotientMap_isClosedImmersion (hπ : IsFiniteLevelQuotient ρ H π)
    (hπ₁ : IsFiniteLevelQuotient ρ₁ H₁ π₁) (φ : M ⟶ M₁) [IsOpenImmersion φ]
    [IsClosedImmersion φ] (hφ : ∀ γ ∈ H, (ρ γ).toHom ≫ φ = φ ≫ (ρ₁ (ϕ γ)).toHom)
    (hϕ : ∀ δ ∈ H₁, ∃ γ ∈ H, ϕ γ = δ)
    (φbar : Q ⟶ Q₁) (hbar : π ≫ φbar = φ ≫ π₁) : IsClosedImmersion φbar := by
  have : IsClosedImmersion (V hπ hπ₁ φ hφ hϕ).ι :=
    IsClosedImmersion.of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]; exact isClosed_V hπ hπ₁ φ hφ hϕ)
  rw [← φbarV_ι hπ hπ₁ φ hφ hϕ φbar hbar]; infer_instance



end VasiuICM.FiniteLevel

#print axioms VasiuICM.FiniteLevel.quotientMap_isOpenImmersion
#print axioms VasiuICM.FiniteLevel.quotientMap_isClosedImmersion
