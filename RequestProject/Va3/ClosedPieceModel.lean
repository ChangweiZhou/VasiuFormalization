import RequestProject.Va3.LevelClopenPiece
import RequestProject.Va3.ClosedPieceFamily
import RequestProject.Va3.LevelRegularAll
import RequestProject.Conditional.Va3InducedLimit

/-!
# The closed piece `𝓜 = ⋂ π_K⁻¹(V_K)` of a full model (Va3 6.2.3, direction 1)

Va3 6.2.3 (`Va3_2003.tex`, proof of 6.2.3): "the Zariski closure of `Sh_{H₁}(G₁,X₁)` in
`Sh_p(G₂,X₂,H₂)` is the integral canonical model". Here:

* `C` is a full model for `Γ = G₂(𝔸_f^{(p)})` with finite transitions;
* `N` (with levels `DN`) is the generic tower `Sh(G₁,X₁)/H_{1,p}` of `Γ₁ = G₁(𝔸_f^{(p)})`, and
  `ψ : N ⟶ C.model` is `ϕ`-equivariant (the inclusion of `Sh(G₁)` into the generic fibre);
* (I2) `GenericLevelEmbedding K₁ K₂`: at a level `K₂` with `ϕ⁻¹K₂ = K₁`, the map induced by `ψ` from
  `Sh_{K₁}(G₁)` to the generic fibre of `C.model/K₂` is an open immersion with closed range (Va3 3.2.14
  and the generic part of 3.2.15, proved from Deligne's argument in `PrimeToPLevelLink`).

At such a level the closure `Vset K₂` of the image of `N` is open and closed (`admissible_of_embedding`,
by `π`-normality of the level, OPEN-7); with (I2) at all levels, these levels are cofinal
(`cofinal`), so the closed piece `model := inter W` is defined, carries the `Γ₁`-action, and is flat.
-/

noncomputable section

namespace VasiuICM.Va3.ClosedPieceModel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel VasiuICM.ICMGeometry
  VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion VasiuICM.Va3.ClosedPiece

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] [IsTopologicalGroup Γ₁]
  {T : HealthyRegularTestClass O} (C : FullPrimeToPSourceConclusion Γ T)
  (ϕ : Γ₁ →* Γ) {N : Scheme.{0}} {sN : N ⟶ genericBase O} {ρN : HeckeAction Γ₁ sN}
  (DN : FiniteLevelSystem ρN) (ψ : N ⟶ C.model)

/-- **(I2) The generic embedding at a level** (Va3 3.2.14 and 3.2.15, generic part). -/
structure GenericLevelEmbedding (K₁ : CompactOpenSubgroup Γ₁) (K₂ : CompactOpenSubgroup Γ) where
  comap_eq : K₂.toSubgroup.comap ϕ = K₁.toSubgroup
  j : (DN K₁).Q ⟶ genericFibre (C.levels K₂).structMor
  isOpenImmersion : IsOpenImmersion j
  isClosed_range : IsClosed (Set.range j.base)
  fac : (DN K₁).proj ≫ j ≫ genericFibreProj _ = ψ ≫ (C.levels K₂).proj

variable {C ϕ DN ψ}

theorem image_range_eq {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hs : Function.Surjective (DN K₁).proj) :
    (C.levels K₂).proj.base '' Set.range ψ.base =
      (genericFibreProj (C.levels K₂).structMor).base '' Set.range E.j.base := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨E.j.base ((DN K₁).proj.base x), ⟨_, rfl⟩, ?_⟩
    have := congrArg (fun φ : N ⟶ (C.levels K₂).Q => φ.base x) E.fac
    simpa [Scheme.Hom.comp_apply] using this
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hs z
    refine ⟨ψ.base x, ⟨x, rfl⟩, ?_⟩
    have := congrArg (fun φ : N ⟶ (C.levels K₂).Q => φ.base x) E.fac
    simpa [Scheme.Hom.comp_apply] using this.symm

theorem isRegular_ϖ {ϖ : O} (hϖ : Irreducible ϖ) :
    IsRegular ((Scheme.ΓSpecIso (CommRingCat.of O)).inv ϖ) := by
  refine IsRegular.of_ne_zero ?_
  intro h0
  have : ϖ = 0 := by
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of O)).hom h0
    simpa using this
  exact hϖ.ne_zero this

/-- At an embedded level, the closure of the image of `N` meets the generic fibre in the image of
the embedding. -/
theorem vset_inter
    (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C.levels.transition h)) {ϖ : O} (hϖ : Irreducible ϖ)
    {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hs : Function.Surjective (DN K₁).proj) :
    (genericFibreProj (C.levels K₂).structMor).base ⁻¹' Vset C.levels (Set.range ψ.base) K₂ =
      Set.range E.j.base := by
  have hpn := (levelRegular_of_finite C hfin K₂).piNormal _ (isRegular_ϖ hϖ)
  have := E.isOpenImmersion
  have hZ : IsClopen (Set.range E.j.base) := ⟨E.isClosed_range, E.j.isOpenEmbedding.isOpen_range⟩
  have key := (LevelPiece.isClopen_closure_image hϖ (C.levels K₂).structMor hpn _ hZ).2
  have := genericInclusion_isOpenImmersion O
  have : IsOpenImmersion (genericFibreProj (C.levels K₂).structMor) := by
    show IsOpenImmersion (pullback.fst _ _); infer_instance
  have hinj := (genericFibreProj (C.levels K₂).structMor).isOpenEmbedding.injective
  unfold Vset
  rw [image_range_eq E hs]
  ext x
  constructor
  · intro hx
    have : (genericFibreProj (C.levels K₂).structMor).base x ∈
        closure ((genericFibreProj (C.levels K₂).structMor).base '' Set.range E.j.base) ∩
          Set.range (genericFibreProj (C.levels K₂).structMor).base := ⟨hx, x, rfl⟩
    rw [key] at this
    obtain ⟨y, hy, hyx⟩ := this
    rw [← hinj hyx]; exact hy
  · intro hx
    exact subset_closure ⟨x, hx, rfl⟩

/-- **An embedded level is admissible**: the closure of the image of `N` is open (and closed). -/
theorem admissible_of_embedding
    (hfin : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (C.levels.transition h)) {ϖ : O} (hϖ : Irreducible ϖ)
    {K₁ : CompactOpenSubgroup Γ₁} {K₂ : CompactOpenSubgroup Γ}
    (E : GenericLevelEmbedding C ϕ DN ψ K₁ K₂) (hs : Function.Surjective (DN K₁).proj) :
    Admissible C.levels (Set.range ψ.base) K₂ := by
  have hpn := (levelRegular_of_finite C hfin K₂).piNormal _ (isRegular_ϖ hϖ)
  have := E.isOpenImmersion
  have hZ : IsClopen (Set.range E.j.base) := ⟨E.isClosed_range, E.j.isOpenEmbedding.isOpen_range⟩
  have key := LevelPiece.isClopen_closure_image hϖ (C.levels K₂).structMor hpn _ hZ
  unfold Admissible Vset
  rw [image_range_eq E hs]
  exact key.1.isOpen

variable (C ϕ DN ψ)

/-- **The inputs of the construction.** -/
structure Inputs where
  /-- The transitions of the full model of `(G₂,X₂)` are finite (Va3 3.2.3 2)). -/
  finite : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
    IsFinite (C.levels.transition h)
  /-- A uniformizer of `O`. -/
  ϖ : O
  irreducible : Irreducible ϖ
  /-- `ϕ : G₁(𝔸_f^{(p)}) → G₂(𝔸_f^{(p)})` is continuous with compact pull-backs of levels. -/
  continuous : Continuous ϕ
  proper : ∀ K₂ : CompactOpenSubgroup Γ, IsCompact (ϕ ⁻¹' (K₂ : Set Γ))
  /-- (I2) at every level `K₁`, below any given `K₀ ⊇ ϕ(K₁)`. -/
  embed : ∀ (K₁ : CompactOpenSubgroup Γ₁) (K₀ : CompactOpenSubgroup Γ),
    K₁.toSubgroup.map ϕ ≤ K₀.toSubgroup → ∃ K₂ : CompactOpenSubgroup Γ,
      K₂.toSubgroup ≤ K₀.toSubgroup ∧ Nonempty (GenericLevelEmbedding C ϕ DN ψ K₁ K₂)
  /-- The projections of the generic tower are surjective. -/
  surj : ∀ K₁, Function.Surjective (DN K₁).proj
  /-- `ψ` is `ϕ`-equivariant. -/
  equivariant : ∀ γ : Γ₁, (ρN γ).toHom ≫ ψ = ψ ≫ (C.action (ϕ γ)).toHom
  /-- every level `K₁` maps into some level of `Γ`. -/
  bound : ∀ K₁ : CompactOpenSubgroup Γ₁, ∃ K₀ : CompactOpenSubgroup Γ,
    K₁.toSubgroup.map ϕ ≤ K₀.toSubgroup
  /-- `ψ` lies over the generic point. -/
  liesOver : ψ ≫ C.structureMorphism = sN ≫ genericInclusion O
  /-- `N = Sh(G₁,X₁)/H_{1,p}` is the limit of its levels (T2). -/
  isLimit : IsLimitOfAllLevels DN
  /-- The transitions of the generic tower are finite (T2). -/
  finite₁ : ∀ ⦃K K' : CompactOpenSubgroup Γ₁⦄ (h : K.toSubgroup ≤ K'.toSubgroup),
    IsFinite (DN.transition h)

variable {C ϕ DN ψ}

/-- Admissible levels are cofinal. -/
theorem cofinal (I : Inputs C ϕ DN ψ) (K : CompactOpenSubgroup Γ) : ∃ K' : CompactOpenSubgroup Γ,
    K'.toSubgroup ≤ K.toSubgroup ∧ Admissible C.levels (Set.range ψ.base) K' := by
  obtain ⟨K₂, hle, ⟨E⟩⟩ := I.embed (FiniteLevel.InducedQuotient.comapLevel ϕ I.continuous I.proper K) K
    (FiniteLevel.InducedQuotient.comapLevel_map_le ϕ I.continuous I.proper K)
  exact ⟨K₂, hle, admissible_of_embedding I.finite I.irreducible E (I.surj _)⟩

theorem range_stable (I : Inputs C ϕ DN ψ) (γ : Γ₁) : ∀ x ∈ Set.range ψ.base,
    (C.action (ϕ γ)).toHom.base x ∈ Set.range ψ.base := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(ρN γ).toHom.base x, ?_⟩
  rw [← Scheme.Hom.comp_apply, I.equivariant, Scheme.Hom.comp_apply]

variable (C ψ)

/-- The family cutting out the closed piece. -/
abbrev family := W C.levels (Set.range ψ.base)

/-- **The closed piece `𝓜 ⊆ C.model`.** -/
abbrev model : Scheme.{0} := ClopenInter.inter (family C ψ)

/-- Its inclusion, a closed immersion. -/
abbrev incl : model C ψ ⟶ C.model := ClopenInter.interι _

/-- Its structure morphism. -/
abbrev structureMorphism : model C ψ ⟶ baseScheme O := incl C ψ ≫ C.structureMorphism

variable {C ψ}

/-- **The `Γ₁`-action on the closed piece.** -/
def action (I : Inputs C ϕ DN ψ) : HeckeAction Γ₁ (structureMorphism C ψ) :=
  ClopenInter.interAction C.action ϕ (family C ψ) (isClosed_W C.levels _)
    (stable_W C.levels _ ϕ (range_stable I) (cofinal I))

@[reassoc] theorem action_incl (I : Inputs C ϕ DN ψ) (γ : Γ₁) :
    ((action I) γ).toHom ≫ incl C ψ = incl C ψ ≫ (C.action (ϕ γ)).toHom :=
  ClopenInter.interAction_ι _ _ _ _ _ γ

/-- **The closed piece is flat.** -/
theorem flat (I : Inputs C ϕ DN ψ) : Flat (structureMorphism C ψ) := by
  obtain ⟨K, -, hK⟩ := cofinal I C.baseLevel
  have : Nonempty {K : CompactOpenSubgroup Γ // Admissible C.levels (Set.range ψ.base) K} :=
    ⟨⟨K, hK⟩⟩
  exact ClopenInter.flat_inter _ (directed_W C.levels _ (cofinal I)) (isClosed_W C.levels _)
    C.structureMorphism (hg := C.core.flat)

variable (C ψ)

/-- `ψ` factors through the closed piece. -/
def lift : N ⟶ model C ψ :=
  ClopenInter.lift _ ψ fun K => by
    rintro _ ⟨x, rfl⟩
    exact subset_Wset C.levels _ K.1 ⟨x, rfl⟩

omit [IsDomain O] [IsDiscreteValuationRing O] in
@[reassoc (attr := simp)] theorem lift_incl : lift C ψ ≫ incl C ψ = ψ :=
  ClopenInter.lift_interι _ _ _

end VasiuICM.Va3.ClosedPieceModel
