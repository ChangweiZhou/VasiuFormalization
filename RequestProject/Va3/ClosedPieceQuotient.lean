import RequestProject.Va3.ClosedPieceLevel
import RequestProject.Va3.TowerInvariants
import RequestProject.Va3.GenericFibreInvariants
import RequestProject.Va3.InvarianceFromInvariants
import RequestProject.Vasiu.GenericFibreRange

/-!
# The levels of the closed piece are its quotients

`q K₁ : 𝓜 ⟶ V K₁` is the quotient of the closed piece by `K₁` (`isFiniteLevelQuotient_q`): it remains to
see that `K₁`-invariant sections over the preimage of an affine open `W ⊆ V K₁` come from `W`
(`q_exists_app`). Over the generic fibre of `V K₁`, which is `Sh_{K₁}(G₁)` (`jV`), this is the quotient
statement for the generic tower `N = Sh(G₁)/H_{1,p}`, transported along the open immersion `N ⟶ 𝓜`
(OPEN-9); then `π`-normality of the level and flatness of `𝓜` give it over `W`.
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPieceModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPiece

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} {C : FullPrimeToPSourceConclusion Γ T}
  {ϕ : Γ₁ →* Γ} {N : Scheme.{0}} {sN : N ⟶ genericBase O} {ρN : HeckeAction Γ₁ sN}
  {DN : FiniteLevelSystem ρN} {ψ : N ⟶ C.model} (I : Inputs C ϕ DN ψ)

include I

/-- **`Sh_{K₁}(G₁)` as the generic part of `V K₁`.** -/
def jV (K₁ : CompactOpenSubgroup Γ₁) : (DN K₁).Q ⟶ (V I K₁ : Scheme) :=
  IsOpenImmersion.lift (V I K₁).ι ((emb I K₁).2.j ≫ genericFibreProj _) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : (emb I K₁).2.j.base x ∈ Set.range (emb I K₁).2.j.base := ⟨x, rfl⟩
    rw [← vset_inter I.finite I.irreducible (emb I K₁).2 (I.surj K₁)] at hx
    exact hx)

@[reassoc (attr := simp)] theorem jV_ι (K₁ : CompactOpenSubgroup Γ₁) :
    jV I K₁ ≫ (V I K₁).ι = (emb I K₁).2.j ≫ genericFibreProj _ :=
  IsOpenImmersion.lift_fac _ _ _

instance (K₁ : CompactOpenSubgroup Γ₁) : IsOpenImmersion (jV I K₁) := by
  have := (emb I K₁).2.isOpenImmersion
  have := isOpenImmersion_genericFibreProj (C.levels (lev I K₁)).structMor
  have : IsOpenImmersion (jV I K₁ ≫ (V I K₁).ι) := by rw [jV_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (V I K₁).ι

theorem proj_jV (K₁ : CompactOpenSubgroup Γ₁) : (DN K₁).proj ≫ jV I K₁ = lift C ψ ≫ q I K₁ := by
  rw [← cancel_mono (V I K₁).ι, Category.assoc, jV_ι, Category.assoc, q_ι, lift_incl_assoc,
    (emb I K₁).2.fac]

theorem isOpenImmersion_lift : IsOpenImmersion (lift C ψ) := by
  have he : lift C ψ = liftη I ≫ genericFibreProj (structureMorphism C ψ) := (liftη_proj I).symm
  have : IsIso (liftη I) := (genericIso I).isIso_inv
  have := isOpenImmersion_genericFibreProj (structureMorphism C ψ)
  rw [he]; infer_instance

theorem lift_action (γ : Γ₁) : (ρN γ).toHom ≫ lift C ψ = lift C ψ ≫ ((action I) γ).toHom := by
  rw [← cancel_mono (incl C ψ), Category.assoc, lift_incl, Category.assoc, action_incl,
    lift_incl_assoc, I.equivariant]

omit I in
theorem mem_range_gi_iff {ϖ : O} (hϖ : Irreducible ϖ) (p : baseScheme O) :
    p ∈ Set.range (genericInclusion O).base ↔
      p ∈ (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) := by
  have := genericInclusion_isOpenImmersion O
  rw [← LevelPiece.opensRange_genericInclusion hϖ]; rfl

/-- The generic part of `V K₁` lies in the image of `Sh_{K₁}(G₁)`. -/
theorem generic_le_range_jV (K₁ : CompactOpenSubgroup Γ₁) :
    ((V I K₁).ι ≫ (C.levels (lev I K₁)).structMor) ⁻¹ᵁ
        (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ) ≤
      (jV I K₁).opensRange := by
  intro v hv
  have hv' : ((V I K₁).ι ≫ (C.levels (lev I K₁)).structMor).base v ∈
      Set.range (genericInclusion O).base := (mem_range_gi_iff I.irreducible _).2 hv
  have hy : (V I K₁).ι.base v ∈ Set.range (genericFibreProj (C.levels (lev I K₁)).structMor).base := by
    rw [genericFibreProj_range_eq_preimage]; exact hv'
  obtain ⟨y, hyv⟩ := hy
  have hyV : y ∈ (genericFibreProj (C.levels (lev I K₁)).structMor).base ⁻¹'
      Vset C.levels (Set.range ψ.base) (lev I K₁) := by
    show _ ∈ Vset C.levels (Set.range ψ.base) (lev I K₁)
    rw [hyv]
    have : (V I K₁).ι.base v ∈ Set.range (V I K₁).ι.base := ⟨v, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  rw [vset_inter I.finite I.irreducible (emb I K₁).2 (I.surj K₁)] at hyV
  obtain ⟨x, rfl⟩ := hyV
  refine ⟨x, (V I K₁).ι.isOpenEmbedding.injective ?_⟩
  rw [← hyv, ← Scheme.Hom.comp_apply, jV_ι, Scheme.Hom.comp_apply]

/-- The preimage of `Sh_{K₁}(G₁)` in the closed piece lies in the image of `N`. -/
theorem preimage_range_jV_le (K₁ : CompactOpenSubgroup Γ₁) (x : model C ψ)
    (hx : (q I K₁).base x ∈ Set.range (jV I K₁).base) : x ∈ Set.range (lift C ψ).base := by
  obtain ⟨y, hy⟩ := hx
  have hm : incl C ψ ≫ C.structureMorphism =
      q I K₁ ≫ (V I K₁).ι ≫ (C.levels (lev I K₁)).structMor := by
    rw [q_ι_assoc, FiniteLevelQuotient.proj_structMor]
  have hm' : jV I K₁ ≫ (V I K₁).ι ≫ (C.levels (lev I K₁)).structMor =
      (emb I K₁).2.j ≫ genericFibreProj _ ≫ (C.levels (lev I K₁)).structMor := by
    rw [jV_ι_assoc]
  have e1 := congrArg (fun φ : model C ψ ⟶ baseScheme O => φ.base x) hm
  have e2 := congrArg (fun φ : (DN K₁).Q ⟶ baseScheme O => φ.base y) hm'
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e1 e2
  have hgen : x ∈ (structureMorphism C ψ).base ⁻¹' Set.range (genericInclusion O).base := by
    show (C.structureMorphism).base ((incl C ψ).base x) ∈ Set.range (genericInclusion O).base
    rw [e1, ← hy, e2]
    have : (genericFibreProj (C.levels (lev I K₁)).structMor).base ((emb I K₁).2.j.base y) ∈
        Set.range (genericFibreProj (C.levels (lev I K₁)).structMor).base := ⟨_, rfl⟩
    rw [genericFibreProj_range_eq_preimage] at this
    exact this
  rw [← genericFibreProj_range_eq_preimage] at hgen
  obtain ⟨z, rfl⟩ := hgen
  refine ⟨(θ I).base z, ?_⟩
  have := congrArg (fun φ : genericModel (C := C) (ψ := ψ) ⟶ model C ψ => φ.base z)
    (show θ I ≫ lift C ψ = genericFibreProj (structureMorphism C ψ) by
      rw [← liftη_proj I, ← Category.assoc, θ_liftη I, Category.id_comp])
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
  exact this

variable [TotallyDisconnectedSpace Γ₁]

/-- **Invariant sections come from the level** (the generic quotient statement, transported). -/
theorem q_exists_app (K₁ : CompactOpenSubgroup Γ₁) (W : (V I K₁ : Scheme).Opens)
    (hW : IsAffineOpen W) (b : Γ(model C ψ, q I K₁ ⁻¹ᵁ W))
    (hb : ∀ k, InvarianceTransfer.secMap (GeometricLevelQuotient.τ (action I) K₁.toSubgroup)
      (q I K₁) (fun k => q_invariant I K₁ k.1 k.2) k W b = b) :
    ∃ a, (q I K₁).app W a = b := by
  have := isOpenImmersion_lift I
  set π := (Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ
  set gV := (V I K₁).ι ≫ (C.levels (lev I K₁)).structMor
  have hπ : IsRegular π := isRegular_ϖ I.irreducible
  have hpn : FlatTorsion.PiNormal gV π :=
    ((levelRegular_of_finite C I.finite (lev I K₁)).piNormal π hπ).comp_openImmersion _
  have hflat := flat I
  -- the generic statement
  have hgen : ∀ O' : (V I K₁ : Scheme).Opens, O' ≤ gV ⁻¹ᵁ (baseScheme O).basicOpen π →
      IsAffineOpen O' → ∀ b' : Γ(model C ψ, q I K₁ ⁻¹ᵁ O'),
      (∀ k, InvarianceTransfer.secMap (GeometricLevelQuotient.τ (action I) K₁.toSubgroup)
        (q I K₁) (fun k => q_invariant I K₁ k.1 k.2) k O' b' = b') →
      ∃ a, (q I K₁).app O' a = b' := by
    intro O' hO' hO'a b' hb'
    exact GenericFibreInvariants.exists_app_of_openImmersion
      (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I K₁)
      (fun k => q_invariant I K₁ k.1 k.2) (TowerInvariants.σT K₁) (DN K₁).proj
      (TowerInvariants.proj_invariantT DN K₁) (lift C ψ) (jV I K₁) (proj_jV I K₁)
      (fun k => lift_action I k.1)
      (fun x hx => preimage_range_jV_le I K₁ x hx)
      (fun P hP b'' hb'' => TowerInvariants.exists_app_of_invariant DN I.isLimit I.finite₁ K₁ P hP
        b'' hb'')
      O' (hO'.trans (generic_le_range_jV I K₁)) hO'a b' hb'
  obtain ⟨m, a, hma⟩ := GenericFibreInvariants.exists_pow_mul_of_generic
    (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I K₁)
    (fun k => q_invariant I K₁ k.1 k.2) gV π hgen W hW b hb
  have hπq : (q I K₁).app W (gV.appLE ⊤ W le_top π) =
      (structureMorphism C ψ).appLE ⊤ (q I K₁ ⁻¹ᵁ W) le_top π := by
    have hqf : q I K₁ ≫ gV = structureMorphism C ψ := by
      rw [q_ι_assoc, FiniteLevelQuotient.proj_structMor]
    have h := Scheme.Hom.appLE_comp_appLE (q I K₁) gV ⊤ W (q I K₁ ⁻¹ᵁ W) le_top le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h
    have h2 := congrArg (fun φ => φ π) h
    exact h2.trans (congrArg (fun φ : Γ(baseScheme O, ⊤) ⟶ Γ(model C ψ, q I K₁ ⁻¹ᵁ W) => φ π)
      (GeometricQuotient.appLE_congr' hqf ⊤ (q I K₁ ⁻¹ᵁ W) _ le_top))
  have : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  exact InvarianceFromInvariants.invariant_of_generic _ W (gV.appLE ⊤ W le_top π)
    (letI := ((q I K₁).app W).hom.toAlgebra
     ⟨fun x => (q I K₁).isIntegral_app W hW x⟩)
    (q_app_injective I K₁ W)
    (fun n b' h => by
      rw [hπq] at h
      exact FlatTorsion.eq_zero_of_pow_mul (structureMorphism C ψ) π hπ (q I K₁ ⁻¹ᵁ W)
        (IsAffineHom.isAffine_preimage W hW) n b' h)
    (hpn W hW).2 b ⟨m, a, hma⟩

/-- **`q K₁` is the quotient of the closed piece by `K₁`.** -/
theorem isFiniteLevelQuotient_q (K₁ : CompactOpenSubgroup Γ₁) :
    IsFiniteLevelQuotient (action I) K₁.toSubgroup (q I K₁) := by
  have : CompactSpace K₁.toSubgroup := isCompact_iff_compactSpace.1 K₁.isCompact'
  exact GeometricLevelQuotient.isFiniteLevelQuotient (action I) K₁.toSubgroup (q I K₁)
    (q_invariant I K₁) (q_surjective I K₁) (fun W _ => q_app_injective I K₁ W)
    (q_isOpen_stab I K₁) (q_exists_app I K₁)

/-- **The levels of the closed piece.** -/
def levels : FiniteLevelSystem (action I) := fun K₁ => ⟨_, q I K₁, isFiniteLevelQuotient_q I K₁⟩

end VasiuICM.Va3.ClosedPieceModel
