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

variable {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
  (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂)

/-- **`Sh_{K₁}(G₁)` as the generic part of `V K₁`.** -/
def jV : (DN K₁).Q ⟶ (V I E : Scheme) :=
  IsOpenImmersion.lift (V I E).ι (E.j ≫ genericFibreProj _) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : E.j.base x ∈ Set.range E.j.base := ⟨x, rfl⟩
    rw [← vset_inter I.finite I.irreducible E (I.surj K₁)] at hx
    exact hx)

@[reassoc (attr := simp)] theorem jV_ι :
    jV I E ≫ (V I E).ι = E.j ≫ genericFibreProj _ :=
  IsOpenImmersion.lift_fac _ _ _

instance : IsOpenImmersion (jV I E) := by
  have := E.isOpenImmersion
  have := isOpenImmersion_genericFibreProj (C.levels (K₂)).structMor
  have : IsOpenImmersion (jV I E ≫ (V I E).ι) := by rw [jV_ι]; infer_instance
  exact IsOpenImmersion.of_comp _ (V I E).ι

theorem proj_jV : (DN K₁).proj ≫ jV I E = lift C ψ ≫ q I E := by
  rw [← cancel_mono (V I E).ι, Category.assoc, jV_ι, Category.assoc, q_ι, lift_incl_assoc,
    E.fac]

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
theorem generic_le_range_jV :
    ((V I E).ι ≫ (C.levels (K₂)).structMor) ⁻¹ᵁ
        (baseScheme O).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ) ≤
      (jV I E).opensRange := by
  intro v hv
  have hv' : ((V I E).ι ≫ (C.levels (K₂)).structMor).base v ∈
      Set.range (genericInclusion O).base := (mem_range_gi_iff I.irreducible _).2 hv
  have hy : (V I E).ι.base v ∈ Set.range (genericFibreProj (C.levels (K₂)).structMor).base := by
    rw [genericFibreProj_range_eq_preimage]; exact hv'
  obtain ⟨y, hyv⟩ := hy
  have hyV : y ∈ (genericFibreProj (C.levels (K₂)).structMor).base ⁻¹'
      Vset C.levels (Set.range ψ.base) (K₂) := by
    show _ ∈ Vset C.levels (Set.range ψ.base) (K₂)
    rw [hyv]
    have : (V I E).ι.base v ∈ Set.range (V I E).ι.base := ⟨v, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  rw [vset_inter I.finite I.irreducible E (I.surj K₁)] at hyV
  obtain ⟨x, rfl⟩ := hyV
  refine ⟨x, (V I E).ι.isOpenEmbedding.injective ?_⟩
  rw [← hyv, ← Scheme.Hom.comp_apply, jV_ι, Scheme.Hom.comp_apply]

/-- The preimage of `Sh_{K₁}(G₁)` in the closed piece lies in the image of `N`. -/
theorem preimage_range_jV_le (x : model C ψ)
    (hx : (q I E).base x ∈ Set.range (jV I E).base) : x ∈ Set.range (lift C ψ).base := by
  obtain ⟨y, hy⟩ := hx
  have hm : incl C ψ ≫ C.structureMorphism =
      q I E ≫ (V I E).ι ≫ (C.levels (K₂)).structMor := by
    rw [q_ι_assoc, FiniteLevelQuotient.proj_structMor]
  have hm' : jV I E ≫ (V I E).ι ≫ (C.levels (K₂)).structMor =
      E.j ≫ genericFibreProj _ ≫ (C.levels (K₂)).structMor := by
    rw [jV_ι_assoc]
  have e1 := congrArg (fun φ : model C ψ ⟶ baseScheme O => φ.base x) hm
  have e2 := congrArg (fun φ : (DN K₁).Q ⟶ baseScheme O => φ.base y) hm'
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at e1 e2
  have hgen : x ∈ (structureMorphism C ψ).base ⁻¹' Set.range (genericInclusion O).base := by
    show (C.structureMorphism).base ((incl C ψ).base x) ∈ Set.range (genericInclusion O).base
    rw [e1, ← hy, e2]
    have : (genericFibreProj (C.levels (K₂)).structMor).base (E.j.base y) ∈
        Set.range (genericFibreProj (C.levels (K₂)).structMor).base := ⟨_, rfl⟩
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
theorem q_exists_app (W : (V I E : Scheme).Opens)
    (hW : IsAffineOpen W) (b : Γ(model C ψ, q I E ⁻¹ᵁ W))
    (hb : ∀ k, InvarianceTransfer.secMap (GeometricLevelQuotient.τ (action I) K₁.toSubgroup)
      (q I E) (fun k => q_invariant I E k.1 k.2) k W b = b) :
    ∃ a, (q I E).app W a = b := by
  have := isOpenImmersion_lift I
  set π := (Scheme.ΓSpecIso (CommRingCat.of O)).inv I.ϖ
  set gV := (V I E).ι ≫ (C.levels (K₂)).structMor
  have hπ : IsRegular π := isRegular_ϖ I.irreducible
  have hpn : FlatTorsion.PiNormal gV π :=
    ((levelRegular_of_finite C I.finite (K₂)).piNormal π hπ).comp_openImmersion _
  have hflat := flat I
  -- the generic statement
  have hgen : ∀ O' : (V I E : Scheme).Opens, O' ≤ gV ⁻¹ᵁ (baseScheme O).basicOpen π →
      IsAffineOpen O' → ∀ b' : Γ(model C ψ, q I E ⁻¹ᵁ O'),
      (∀ k, InvarianceTransfer.secMap (GeometricLevelQuotient.τ (action I) K₁.toSubgroup)
        (q I E) (fun k => q_invariant I E k.1 k.2) k O' b' = b') →
      ∃ a, (q I E).app O' a = b' := by
    intro O' hO' hO'a b' hb'
    exact GenericFibreInvariants.exists_app_of_openImmersion
      (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I E)
      (fun k => q_invariant I E k.1 k.2) (TowerInvariants.σT K₁) (DN K₁).proj
      (TowerInvariants.proj_invariantT DN K₁) (lift C ψ) (jV I E) (proj_jV I E)
      (fun k => lift_action I k.1)
      (fun x hx => preimage_range_jV_le I E x hx)
      (fun P hP b'' hb'' => TowerInvariants.exists_app_of_invariant DN I.isLimit I.finite₁ K₁ P hP
        b'' hb'')
      O' (hO'.trans (generic_le_range_jV I E)) hO'a b' hb'
  obtain ⟨m, a, hma⟩ := GenericFibreInvariants.exists_pow_mul_of_generic
    (GeometricLevelQuotient.τ (action I) K₁.toSubgroup) (q I E)
    (fun k => q_invariant I E k.1 k.2) gV π hgen W hW b hb
  have hπq : (q I E).app W (gV.appLE ⊤ W le_top π) =
      (structureMorphism C ψ).appLE ⊤ (q I E ⁻¹ᵁ W) le_top π := by
    have hqf : q I E ≫ gV = structureMorphism C ψ := by
      rw [q_ι_assoc, FiniteLevelQuotient.proj_structMor]
    have h := Scheme.Hom.appLE_comp_appLE (q I E) gV ⊤ W (q I E ⁻¹ᵁ W) le_top le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h
    have h2 := congrArg (fun φ => φ π) h
    exact h2.trans (congrArg (fun φ : Γ(baseScheme O, ⊤) ⟶ Γ(model C ψ, q I E ⁻¹ᵁ W) => φ π)
      (GeometricQuotient.appLE_congr' hqf ⊤ (q I E ⁻¹ᵁ W) _ le_top))
  have : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  exact InvarianceFromInvariants.invariant_of_generic _ W (gV.appLE ⊤ W le_top π)
    (letI := ((q I E).app W).hom.toAlgebra
     ⟨fun x => (q I E).isIntegral_app W hW x⟩)
    (q_app_injective I E W)
    (fun n b' h => by
      rw [hπq] at h
      exact FlatTorsion.eq_zero_of_pow_mul (structureMorphism C ψ) π hπ (q I E ⁻¹ᵁ W)
        (IsAffineHom.isAffine_preimage W hW) n b' h)
    (hpn W hW).2 b ⟨m, a, hma⟩

/-- **`q K₁` is the quotient of the closed piece by `K₁`.** -/
theorem isFiniteLevelQuotient_q :
    IsFiniteLevelQuotient (action I) K₁.toSubgroup (q I E) := by
  have : CompactSpace K₁.toSubgroup := isCompact_iff_compactSpace.1 K₁.isCompact'
  exact GeometricLevelQuotient.isFiniteLevelQuotient (action I) K₁.toSubgroup (q I E)
    (q_invariant I E) (q_surjective I E) (fun W _ => q_app_injective I E W)
    (q_isOpen_stab I E) (q_exists_app I E)

/-- **The levels of the closed piece.** -/
abbrev levels : FiniteLevelSystem (action I) := fun K₁ =>
  ⟨_, q I (emb I K₁).2, isFiniteLevelQuotient_q I (emb I K₁).2⟩

end VasiuICM.Va3.ClosedPieceModel
