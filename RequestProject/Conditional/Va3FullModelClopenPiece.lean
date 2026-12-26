import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.Va3ClopenQuotient
import RequestProject.Conditional.Va3ClopenExtensionProperty
import RequestProject.Conditional.HeckeEquivariantICM

/-!
# A stable closed open piece of a full prime-to-`p` model is again one

Source: Va3, Lemma 6.2.3 (`Va2.tex` l. 4710): "the Zariski closure of `Sh_{H₁}(G₁,X₁)` in
`Sh_p(G₂,X₂,H₂)` is the integral canonical model `Sh_p(G₁,X₁,H₁)`. Obviously it has the EP."

`FullPrimeToPSourceConclusion.clopenPiece`: given a full model `C`, a closed open `U ⊆ 𝓜` stable
under the whole prime-to-`p` group and surjective onto the base, the piece `U` with the restricted
action, the pieces `V_K ⊆ 𝓜/K` as finite quotients, and the restricted pro-étale presentations
is a full model in the same sense. Its generic object is its own generic fibre. Identifying that
generic fibre with the Shimura variety of `G₁` is the separate generic input of 6.2.3.
-/

noncomputable section

namespace VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
  VasiuICM.FiniteLevel.ClopenQuotient

variable {O : Type} [CommRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (U : C.model.Opens) (hUc : IsClosed (U : Set C.model))
  (hUall : ∀ γ : Γ, ∀ x ∈ (U : Set C.model), (C.action γ).toHom.base x ∈ (U : Set C.model))

/-- The finite quotient of the piece at level `K`. -/
def pieceLevel (K : CompactOpenSubgroup Γ) :
    FiniteLevelQuotient (restrictActionAll C.action U hUall) K.toSubgroup where
  Q := (V C.action K.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K).isQuotient : Scheme)
  proj := p C.action K.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K).isQuotient
  isQuotient := isQuotient_pAll C.action U hUc hUall (C.levels K).isQuotient

theorem pieceLevel_structMor (K : CompactOpenSubgroup Γ) :
    (pieceLevel C U hUc hUall K).structMor =
      (V C.action K.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K).isQuotient).ι ≫
        (C.levels K).structMor := by
  apply (pieceLevel C U hUc hUall K).isQuotient.hom_ext
  rw [FiniteLevelQuotient.proj_structMor]
  change U.ι ≫ C.structureMorphism = p _ _ _ _ _ _ ≫ _ ≫ _
  rw [p_ι_assoc, FiniteLevelQuotient.proj_structMor]

/-- The finite-level system of the piece. -/
def pieceLevels : FiniteLevelSystem (restrictActionAll C.action U hUall) :=
  fun K => pieceLevel C U hUc hUall K

abbrev Vp (K : CompactOpenSubgroup Γ) : (C.levels K).Q.Opens :=
  V C.action K.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K).isQuotient

@[reassoc] theorem pieceProj_ι (K : CompactOpenSubgroup Γ) :
    (pieceLevels C U hUc hUall K).proj ≫ (Vp C U hUc hUall K).ι = U.ι ≫ (C.levels K).proj :=
  p_ι _ _ _ _ _ _

@[reassoc] theorem pieceTransition_ι {K₁ K₂ : CompactOpenSubgroup Γ}
    (h : K₁.toSubgroup ≤ K₂.toSubgroup) :
    (pieceLevels C U hUc hUall).transition h ≫ (Vp C U hUc hUall K₂).ι =
      (Vp C U hUc hUall K₁).ι ≫ C.levels.transition h := by
  apply (pieceLevels C U hUc hUall K₁).isQuotient.hom_ext
  rw [FiniteLevelSystem.proj_transition_assoc, pieceProj_ι, pieceProj_ι_assoc,
    FiniteLevelSystem.proj_transition]

theorem isClosed_Vp (K : CompactOpenSubgroup Γ) :
    IsClosed ((Vp C U hUc hUall K : (C.levels K).Q.Opens) : Set (C.levels K).Q) := by
  have hr : IsClosed (Set.range (coprod.inl : (⊤_ Scheme.{0}) ⟶ (⊤_ Scheme.{0}) ⨿ (⊤_ Scheme.{0})).base) := by
    rw [(isCompl_range_inl_inr (⊤_ Scheme.{0}) (⊤_ Scheme.{0})).eq_compl]
    exact (coprod.inr : (⊤_ Scheme.{0}) ⟶ (⊤_ Scheme.{0}) ⨿ (⊤_ Scheme.{0})).isOpenEmbedding.isOpen_range.isClosed_compl
  exact hr.preimage (e C.action K.toSubgroup U hUc (fun γ _ => hUall γ)
    (C.levels K).isQuotient).continuous

/-- The indicators are compatible with the transitions. -/
theorem transition_e {K₁ K₂ : CompactOpenSubgroup Γ} (h : K₁.toSubgroup ≤ K₂.toSubgroup) :
    C.levels.transition h ≫ e C.action K₂.toSubgroup U hUc (fun γ _ => hUall γ)
        (C.levels K₂).isQuotient =
      e C.action K₁.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K₁).isQuotient := by
  apply (C.levels K₁).isQuotient.hom_ext
  rw [FiniteLevelSystem.proj_transition_assoc, π_e, π_e]

theorem mem_Vp_of_transition {K₁ K₂ : CompactOpenSubgroup Γ} (h : K₁.toSubgroup ≤ K₂.toSubgroup)
    {x : (C.levels K₁).Q} (hx : C.levels.transition h x ∈ (Vp C U hUc hUall K₂ : Set _)) :
    x ∈ (Vp C U hUc hUall K₁ : Set _) := by
  change e C.action K₁.toSubgroup U hUc (fun γ _ => hUall γ) (C.levels K₁).isQuotient x ∈
    (coprod.inl : (⊤_ Scheme.{0}) ⟶ _).opensRange
  rw [← transition_e C U hUc hUall h, Scheme.Hom.comp_apply]
  exact hx

instance (K : CompactOpenSubgroup Γ) : IsClosedImmersion (Vp C U hUc hUall K).ι :=
  IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]; exact isClosed_Vp C U hUc hUall K)

theorem piece_isSmoothLevelTower : IsSmoothLevelTower (pieceLevels C U hUc hUall) C.baseLevel where
  smooth := by
    intro K hK
    haveI := C.smooth_quotient hK
    change Smooth (pieceLevel C U hUc hUall K).structMor
    rw [pieceLevel_structMor]; infer_instance
  locallyOfFiniteType := by
    intro K hK
    haveI := C.locallyOfFiniteType_quotient hK
    change LocallyOfFiniteType (pieceLevel C U hUc hUall K).structMor
    rw [pieceLevel_structMor]; infer_instance
  quasiCompact := by
    intro K hK
    haveI := C.quasiCompact_quotient hK
    change QuasiCompact (pieceLevel C U hUc hUall K).structMor
    rw [pieceLevel_structMor]; infer_instance
  etale := by
    intro K₁ K₂ h hK₂
    haveI := C.smoothTower.etale h hK₂
    haveI : Etale ((pieceLevels C U hUc hUall).transition h ≫ (Vp C U hUc hUall K₂).ι) := by
      rw [pieceTransition_ι]; infer_instance
    exact Etale.of_comp _ (Vp C U hUc hUall K₂).ι
  finite := by
    intro K₁ K₂ h hK₂
    haveI := C.smoothTower.finite h hK₂
    haveI : IsFinite ((pieceLevels C U hUc hUall).transition h ≫ (Vp C U hUc hUall K₂).ι) := by
      rw [pieceTransition_ι]; infer_instance
    exact IsFinite.of_comp _ (Vp C U hUc hUall K₂).ι
  surjective := by
    intro K₁ K₂ h hK₂
    haveI := C.smoothTower.surjective h hK₂
    constructor
    intro y
    have hyV : (Vp C U hUc hUall K₂).ι y ∈ (Vp C U hUc hUall K₂ : Set _) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (C.levels.transition h).surjective ((Vp C U hUc hUall K₂).ι y)
    have hxV : x ∈ (Vp C U hUc hUall K₁ : Set _) :=
      mem_Vp_of_transition C U hUc hUall h (by rw [hx]; exact hyV)
    rw [← Scheme.Opens.range_ι] at hxV
    obtain ⟨z, rfl⟩ := hxV
    refine ⟨z, (Vp C U hUc hUall K₂).ι.isOpenEmbedding.injective ?_⟩
    change ((pieceLevels C U hUc hUall).transition h ≫ (Vp C U hUc hUall K₂).ι) z = _
    rw [pieceTransition_ι, Scheme.Hom.comp_apply]; exact hx

end VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion

