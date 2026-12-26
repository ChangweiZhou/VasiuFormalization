import RequestProject.Conditional.Va3QuotientClopen
import RequestProject.Conditional.FiniteTransitionProEtaleCover

/-!
# Restricting a level action and its quotient to a stable closed open piece

Source: Va3, Remark 3.2.15 and Lemma 6.2.3 (`Va2.tex` l. 2012–2016, 4710): for an open closed
subscheme `𝓜` of `𝓜₁` stable under `H₀`, `𝓜/H₀` is an open closed subscheme of `𝓜₁/H₀`.

* `restrictAction`: an `H`-stable closed open `U ⊆ M` carries the restricted action of `H`.
* `restrictQuotient`: if `π : M → Q` is a categorical `H`-quotient, a closed open piece `V ⊆ Q`
  and `π|_U : U → V` form a categorical quotient of `U` by the restricted action; `π⁻¹ V = U`.
-/

noncomputable section

namespace VasiuICM.FiniteLevel.ClopenQuotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (H : Subgroup Γ) (U : M.Opens) (hUc : IsClosed (U : Set M))
  (hU : ∀ γ ∈ H, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

include hU in
theorem range_ι_comp_subset {γ : Γ} (hγ : γ ∈ H) :
    Set.range (U.ι ≫ (ρ γ).toHom).base ⊆ Set.range U.ι.base := by
  rintro _ ⟨z, rfl⟩
  rw [U.range_ι, Scheme.Hom.comp_apply]
  apply hU γ hγ
  rw [← U.range_ι]; exact ⟨z, rfl⟩

/-- The restriction of `ρ γ` to `U`. -/
def restrictHom {γ : Γ} (hγ : γ ∈ H) : (U : Scheme) ⟶ (U : Scheme) :=
  IsOpenImmersion.lift U.ι (U.ι ≫ (ρ γ).toHom) (range_ι_comp_subset ρ H U hU hγ)

@[reassoc] theorem restrictHom_ι {γ : Γ} (hγ : γ ∈ H) :
    restrictHom ρ H U hU hγ ≫ U.ι = U.ι ≫ (ρ γ).toHom :=
  IsOpenImmersion.lift_fac _ _ _

theorem restrictHom_comp {γ δ : Γ} (hγ : γ ∈ H) (hδ : δ ∈ H) :
    restrictHom ρ H U hU hδ ≫ restrictHom ρ H U hU hγ =
      restrictHom ρ H U hU (H.mul_mem hγ hδ) := by
  rw [← cancel_mono U.ι, Category.assoc, restrictHom_ι, restrictHom_ι_assoc, restrictHom_ι,
    map_mul, AutOver.toHom_mul]

theorem restrictHom_one : restrictHom ρ H U hU H.one_mem = 𝟙 _ := by
  rw [← cancel_mono U.ι, restrictHom_ι, map_one, AutOver.toHom_one, Category.comp_id,
    Category.id_comp]

/-- `restrictHom` as an automorphism over the base. -/
def restrictAut (γ : H) : AutOver (U.ι ≫ f) :=
  Aut.of (Over.isoMk
    { hom := restrictHom ρ H U hU γ.2
      inv := restrictHom ρ H U hU (H.inv_mem γ.2)
      hom_inv_id := by
        rw [restrictHom_comp]
        rw [← cancel_mono U.ι, restrictHom_ι, inv_mul_cancel, map_one,
          AutOver.toHom_one, Category.comp_id]
        exact (Category.id_comp _).symm
      inv_hom_id := by
        rw [restrictHom_comp]
        rw [← cancel_mono U.ι, restrictHom_ι, mul_inv_cancel, map_one,
          AutOver.toHom_one, Category.comp_id]
        exact (Category.id_comp _).symm }
    (by
      change restrictHom ρ H U hU γ.2 ≫ U.ι ≫ f = U.ι ≫ f
      rw [restrictHom_ι_assoc, AutOver.toHom_over]))

@[simp] theorem restrictAut_toHom (γ : H) :
    (restrictAut ρ H U hU γ).toHom = restrictHom ρ H U hU γ.2 := rfl

/-- **The restricted action of `H` on `U`.** -/
def restrictAction : HeckeAction H (U.ι ≫ f) where
  toFun := restrictAut ρ H U hU
  map_one' := by
    apply AutOver.toHom_injective
    rw [restrictAut_toHom, AutOver.toHom_one]
    exact restrictHom_one ρ H U hU
  map_mul' γ δ := by
    apply AutOver.toHom_injective
    rw [AutOver.toHom_mul, restrictAut_toHom, restrictAut_toHom, restrictAut_toHom,
      restrictHom_comp]

@[reassoc] theorem restrictAction_ι (γ : H) :
    (restrictAction ρ H U hU γ).toHom ≫ U.ι = U.ι ≫ (ρ γ).toHom :=
  restrictHom_ι ρ H U hU γ.2

/-- The complement of `U`, open since `U` is closed. -/
def compl : M.Opens := ⟨(U : Set M)ᶜ, hUc.isOpen_compl⟩

include hU in
theorem compl_stable : ∀ γ ∈ H, ∀ x ∈ ((compl U hUc : M.Opens) : Set M),
    (ρ γ).toHom.base x ∈ ((compl U hUc : M.Opens) : Set M) := by
  intro γ hγ x hx hcon
  apply hx
  have := hU γ⁻¹ (H.inv_mem hγ) _ hcon
  rwa [map_inv, ← Scheme.Hom.comp_apply, AutOver.toHom_hom_inv] at this

theorem isCompl_U_compl : IsCompl U (compl U hUc) := by
  constructor
  · rw [disjoint_iff]; ext x; simp [compl]
  · rw [codisjoint_iff]; ext x
    by_cases hx : x ∈ (U : Set M) <;> simp_all [compl]

def isColimitM : IsColimit (BinaryCofan.mk U.ι (compl U hUc).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _
    (by simpa using isCompl_U_compl U hUc)).some

variable {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ H π)

/-- The indicator `M → ⊤ ⨿ ⊤` of `U`. -/
def indicator : M ⟶ (⊤_ Scheme.{u}) ⨿ (⊤_ Scheme.{u}) :=
  (isColimitM U hUc).desc (BinaryCofan.mk (terminal.from _ ≫ coprod.inl)
    (terminal.from _ ≫ coprod.inr))

@[reassoc] theorem U_indicator : U.ι ≫ indicator U hUc = terminal.from _ ≫ coprod.inl :=
  (isColimitM U hUc).fac _ ⟨.left⟩

@[reassoc] theorem compl_indicator :
    (compl U hUc).ι ≫ indicator U hUc = terminal.from _ ≫ coprod.inr :=
  (isColimitM U hUc).fac _ ⟨.right⟩

include hU in
theorem indicator_invariant : ∀ γ ∈ H, (ρ γ).toHom ≫ indicator U hUc = indicator U hUc := by
  intro γ hγ
  apply BinaryCofan.IsColimit.hom_ext (isColimitM U hUc)
  · change U.ι ≫ _ = U.ι ≫ _
    rw [← Category.assoc, ← restrictHom_ι ρ H U hU hγ, Category.assoc, U_indicator,
      ← Category.assoc, terminal.comp_from]
  · change (compl U hUc).ι ≫ _ = (compl U hUc).ι ≫ _
    rw [← Category.assoc, ← restrictHom_ι ρ H (compl U hUc) (compl_stable ρ H U hUc hU) hγ,
      Category.assoc, compl_indicator, ← Category.assoc, terminal.comp_from]

/-- The indicator on the quotient. -/
def e : Q ⟶ (⊤_ Scheme.{u}) ⨿ (⊤_ Scheme.{u}) :=
  hπ.desc (indicator U hUc) (indicator_invariant ρ H U hUc hU)

@[reassoc] theorem π_e : π ≫ e ρ H U hUc hU hπ = indicator U hUc := hπ.proj_desc _ _

/-- The closed open piece of `Q` over `U`. -/
def V : Q.Opens := e ρ H U hUc hU hπ ⁻¹ᵁ (coprod.inl : ⊤_ Scheme.{u} ⟶ _).opensRange

/-- Its complement. -/
def Vc : Q.Opens := e ρ H U hUc hU hπ ⁻¹ᵁ (coprod.inr : ⊤_ Scheme.{u} ⟶ _).opensRange

theorem isCompl_V_Vc : IsCompl (V ρ H U hUc hU hπ) (Vc ρ H U hUc hU hπ) := by
  have h := isCompl_range_inl_inr (⊤_ Scheme.{u}) (⊤_ Scheme.{u})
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
    have hx : e ρ H U hUc hU hπ x ∈ Set.range (coprod.inl : ⊤_ Scheme.{u} ⟶ _).base ∪
        Set.range (coprod.inr : ⊤_ Scheme.{u} ⟶ _).base := by
      rw [h.codisjoint.eq_top]; trivial
    simpa [Set.mem_union] using hx

def isColimitQ : IsColimit (BinaryCofan.mk (V ρ H U hUc hU hπ).ι (Vc ρ H U hUc hU hπ).ι) :=
  (nonempty_isColimit_binaryCofanMk_of_isCompl _ _
    (by simpa using isCompl_V_Vc ρ H U hUc hU hπ)).some

theorem range_subset_V : Set.range (U.ι ≫ π).base ⊆ Set.range (V ρ H U hUc hU hπ).ι.base := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  change e ρ H U hUc hU hπ ((U.ι ≫ π) z) ∈ (coprod.inl : ⊤_ Scheme.{u} ⟶ _).opensRange
  rw [← Scheme.Hom.comp_apply, Category.assoc, π_e, U_indicator]
  exact ⟨_, rfl⟩

theorem range_subset_Vc :
    Set.range ((compl U hUc).ι ≫ π).base ⊆ Set.range (Vc ρ H U hUc hU hπ).ι.base := by
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  change e ρ H U hUc hU hπ (((compl U hUc).ι ≫ π) z) ∈
    (coprod.inr : ⊤_ Scheme.{u} ⟶ _).opensRange
  rw [← Scheme.Hom.comp_apply, Category.assoc, π_e, compl_indicator]
  exact ⟨_, rfl⟩

/-- `π` restricted to `U`, as a map to `V`. -/
def p : (U : Scheme) ⟶ (V ρ H U hUc hU hπ : Scheme) :=
  IsOpenImmersion.lift _ (U.ι ≫ π) (range_subset_V ρ H U hUc hU hπ)

@[reassoc] theorem p_ι : p ρ H U hUc hU hπ ≫ (V ρ H U hUc hU hπ).ι = U.ι ≫ π :=
  IsOpenImmersion.lift_fac _ _ _

def pc : (compl U hUc : Scheme) ⟶ (Vc ρ H U hUc hU hπ : Scheme) :=
  IsOpenImmersion.lift _ ((compl U hUc).ι ≫ π) (range_subset_Vc ρ H U hUc hU hπ)

@[reassoc] theorem pc_ι : pc ρ H U hUc hU hπ ≫ (Vc ρ H U hUc hU hπ).ι = (compl U hUc).ι ≫ π :=
  IsOpenImmersion.lift_fac _ _ _

/-- **The restricted quotient.** `p : U → V` is a categorical quotient of `U` by the
restricted action of `H`. -/
theorem isQuotient_p : IsFiniteLevelQuotient (restrictAction ρ H U hU) ⊤ (p ρ H U hUc hU hπ) where
  invariant γ _ := by
    rw [← cancel_mono (V ρ H U hUc hU hπ).ι, Category.assoc, p_ι, ← Category.assoc,
      restrictAction_ι, Category.assoc, hπ.invariant γ.1 γ.2]
  universal T g hg := by
    have hgH : ∀ γ : H, restrictHom ρ H U hU γ.2 ≫ g = g := fun γ => hg γ trivial
    let G : M ⟶ T ⨿ Q := (isColimitM U hUc).desc
      (BinaryCofan.mk (g ≫ coprod.inl) ((compl U hUc).ι ≫ π ≫ coprod.inr))
    have hGU : U.ι ≫ G = g ≫ coprod.inl := (isColimitM U hUc).fac _ ⟨.left⟩
    have hGc : (compl U hUc).ι ≫ G = (compl U hUc).ι ≫ π ≫ coprod.inr :=
      (isColimitM U hUc).fac _ ⟨.right⟩
    have hGinv : ∀ γ ∈ H, (ρ γ).toHom ≫ G = G := by
      intro γ hγ
      apply BinaryCofan.IsColimit.hom_ext (isColimitM U hUc)
      · change U.ι ≫ _ = U.ι ≫ _
        rw [← Category.assoc, ← restrictHom_ι ρ H U hU hγ, Category.assoc, hGU,
          ← Category.assoc, hgH ⟨γ, hγ⟩]
      · change (compl U hUc).ι ≫ _ = (compl U hUc).ι ≫ _
        rw [← Category.assoc, ← restrictHom_ι ρ H (compl U hUc) (compl_stable ρ H U hUc hU) hγ,
          Category.assoc, hGc, ← Category.assoc, ← Category.assoc,
          restrictHom_ι ρ H (compl U hUc) (compl_stable ρ H U hUc hU) hγ]
        simp only [Category.assoc, reassoc_of% (hπ.invariant γ hγ)]
    let h : Q ⟶ T ⨿ Q := hπ.desc G hGinv
    have hπh : π ≫ h = G := hπ.proj_desc _ _
    let m : T ⨿ Q ⟶ (⊤_ Scheme.{u}) ⨿ (⊤_ Scheme.{u}) :=
      coprod.map (terminal.from T) (terminal.from Q)
    have hm : h ≫ m = e ρ H U hUc hU hπ := by
      apply hπ.hom_ext
      rw [← Category.assoc, hπh, π_e]
      apply BinaryCofan.IsColimit.hom_ext (isColimitM U hUc)
      · change U.ι ≫ _ = U.ι ≫ _
        rw [← Category.assoc, hGU, U_indicator, Category.assoc, coprod.inl_map, ← Category.assoc,
          terminal.comp_from]
      · change (compl U hUc).ι ≫ _ = (compl U hUc).ι ≫ _
        rw [← Category.assoc, hGc, compl_indicator, Category.assoc, Category.assoc,
          coprod.inr_map, ← Category.assoc, ← Category.assoc, terminal.comp_from]
    have hrange : Set.range ((V ρ H U hUc hU hπ).ι ≫ h).base ⊆
        Set.range (coprod.inl : T ⟶ T ⨿ Q).base := by
      rintro _ ⟨z, rfl⟩
      have hz : e ρ H U hUc hU hπ ((V ρ H U hUc hU hπ).ι z) ∈
          Set.range (coprod.inl : ⊤_ Scheme.{u} ⟶ _).base := by
        have : (V ρ H U hUc hU hπ).ι z ∈ ((V ρ H U hUc hU hπ : Q.Opens) : Set Q) := by
          rw [← Scheme.Opens.range_ι]; exact ⟨z, rfl⟩
        exact this
      have hcov : h ((V ρ H U hUc hU hπ).ι z) ∈ Set.range (coprod.inl : T ⟶ T ⨿ Q).base ∪
          Set.range (coprod.inr : Q ⟶ T ⨿ Q).base := by
        rw [(isCompl_range_inl_inr T Q).codisjoint.eq_top]; trivial
      rcases hcov with hl | ⟨y, hy⟩
      · exact hl
      · exfalso
        rw [← hm, Scheme.Hom.comp_apply, ← hy, ← Scheme.Hom.comp_apply, coprod.inr_map,
          Scheme.Hom.comp_apply] at hz
        exact Set.disjoint_iff.mp (isCompl_range_inl_inr (⊤_ Scheme.{u}) (⊤_ Scheme.{u})).disjoint
          ⟨hz, ⟨_, rfl⟩⟩
    let r : (V ρ H U hUc hU hπ : Scheme) ⟶ T := IsOpenImmersion.lift coprod.inl _ hrange
    have hr : r ≫ coprod.inl = (V ρ H U hUc hU hπ).ι ≫ h := IsOpenImmersion.lift_fac _ _ _
    refine ⟨r, ?_, ?_⟩
    · change p ρ H U hUc hU hπ ≫ r = g
      rw [← cancel_mono (coprod.inl : T ⟶ T ⨿ Q), Category.assoc, hr, p_ι_assoc, hπh, hGU]
    · intro r' hr'
      let h' : Q ⟶ T ⨿ Q := (isColimitQ ρ H U hUc hU hπ).desc
        (BinaryCofan.mk (r' ≫ coprod.inl) ((Vc ρ H U hUc hU hπ).ι ≫ coprod.inr))
      have hV' : (V ρ H U hUc hU hπ).ι ≫ h' = r' ≫ coprod.inl :=
        (isColimitQ ρ H U hUc hU hπ).fac _ ⟨.left⟩
      have hVc' : (Vc ρ H U hUc hU hπ).ι ≫ h' = (Vc ρ H U hUc hU hπ).ι ≫ coprod.inr :=
        (isColimitQ ρ H U hUc hU hπ).fac _ ⟨.right⟩
      have hh' : h' = h := by
        apply hπ.hom_ext
        rw [hπh]
        apply BinaryCofan.IsColimit.hom_ext (isColimitM U hUc)
        · change U.ι ≫ _ = U.ι ≫ _
          rw [hGU, ← Category.assoc, ← p_ι ρ H U hUc hU hπ, Category.assoc, hV',
            ← Category.assoc, hr']
        · change (compl U hUc).ι ≫ _ = (compl U hUc).ι ≫ _
          rw [hGc, ← Category.assoc, ← pc_ι ρ H U hUc hU hπ, Category.assoc, hVc',
            ← Category.assoc, pc_ι, Category.assoc]
      rw [← cancel_mono (coprod.inl : T ⟶ T ⨿ Q), hr, ← hV', hh']

theorem preimage_V : π ⁻¹ᵁ (V ρ H U hUc hU hπ).ι.opensRange = U.ι.opensRange := by
  have hdisj := (isCompl_range_inl_inr (⊤_ Scheme.{u}) (⊤_ Scheme.{u})).disjoint
  ext x
  change π x ∈ Set.range (V ρ H U hUc hU hπ).ι.base ↔ x ∈ Set.range U.ι.base
  constructor
  · rintro ⟨y, hy⟩
    have hyV : (V ρ H U hUc hU hπ).ι y ∈ ((V ρ H U hUc hU hπ : Q.Opens) : Set Q) := by
      rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
    rw [hy] at hyV
    change e ρ H U hUc hU hπ (π x) ∈ Set.range (coprod.inl : ⊤_ Scheme.{u} ⟶ _).base at hyV
    rw [← Scheme.Hom.comp_apply, π_e] at hyV
    by_contra hx
    have hxc : x ∈ ((compl U hUc : M.Opens) : Set M) := by
      intro hxU; apply hx; rw [← Scheme.Opens.range_ι] at hxU; exact hxU
    rw [← Scheme.Opens.range_ι] at hxc
    obtain ⟨z, rfl⟩ := hxc
    rw [← Scheme.Hom.comp_apply, compl_indicator, Scheme.Hom.comp_apply] at hyV
    exact Set.disjoint_iff.mp hdisj ⟨hyV, ⟨_, rfl⟩⟩
  · rintro ⟨z, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← p_ι ρ H U hUc hU hπ, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩

theorem isPullback_p : IsPullback U.ι (p ρ H U hUc hU hπ) π (V ρ H U hUc hU hπ).ι :=
  (IsOpenImmersion.isPullback (p ρ H U hUc hU hπ) U.ι (V ρ H U hUc hU hπ).ι π
    (p_ι ρ H U hUc hU hπ).symm (preimage_V ρ H U hUc hU hπ)).flip

/-- A finite-transition pro-étale presentation of `π` restricts to one of `p`. -/
noncomputable def restrictPresentation
    (D : ProEtale.FiniteTransitionProEtaleCoverData π) :
    ProEtale.FiniteTransitionProEtaleCoverData (p ρ H U hUc hU hπ) :=
  D.of_isPullback (isPullback_p ρ H U hUc hU hπ)

section FullAction

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S}
  (ρ : HeckeAction Γ f) (U : M.Opens) (hUc : IsClosed (U : Set M))
  (hUall : ∀ γ : Γ, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

theorem restrictHom_eq {H₁ H₂ : Subgroup Γ}
    (h₁ : ∀ γ ∈ H₁, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
    (h₂ : ∀ γ ∈ H₂, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
    {γ : Γ} (hγ₁ : γ ∈ H₁) (hγ₂ : γ ∈ H₂) :
    restrictHom ρ H₁ U h₁ hγ₁ = restrictHom ρ H₂ U h₂ hγ₂ := by
  rw [← cancel_mono U.ι, restrictHom_ι, restrictHom_ι]

/-- The action of all of `Γ` on a `Γ`-stable piece. -/
def restrictActionAll : HeckeAction Γ (U.ι ≫ f) :=
  (restrictAction ρ ⊤ U (fun γ _ => hUall γ)).comp Subgroup.topEquiv.symm.toMonoidHom

theorem restrictActionAll_toHom (γ : Γ) :
    (restrictActionAll ρ U hUall γ).toHom =
      restrictHom ρ ⊤ U (fun γ _ => hUall γ) (Subgroup.mem_top γ) := rfl

@[reassoc] theorem restrictActionAll_ι (γ : Γ) :
    (restrictActionAll ρ U hUall γ).toHom ≫ U.ι = U.ι ≫ (ρ γ).toHom :=
  restrictHom_ι ρ ⊤ U (fun γ _ => hUall γ) (Subgroup.mem_top γ)

variable {K : Subgroup Γ} {Q : Scheme.{u}} {π : M ⟶ Q} (hπ : IsFiniteLevelQuotient ρ K π)

/-- **The restricted quotient, for the action of all of `Γ` and the level `K`.** -/
theorem isQuotient_pAll :
    IsFiniteLevelQuotient (restrictActionAll ρ U hUall) K
      (p ρ K U hUc (fun γ _ => hUall γ) hπ) where
  invariant γ hγ := by
    rw [restrictActionAll_toHom, restrictHom_eq ρ U _ (fun γ _ => hUall γ) (Subgroup.mem_top γ) hγ]
    exact (isQuotient_p ρ K U hUc (fun γ _ => hUall γ) hπ).invariant ⟨γ, hγ⟩ trivial
  universal T g hg := by
    refine (isQuotient_p ρ K U hUc (fun γ _ => hUall γ) hπ).universal g ?_
    rintro ⟨γ, hγ⟩ -
    have := hg γ hγ
    rw [restrictActionAll_toHom, restrictHom_eq ρ U _ (fun γ _ => hUall γ) (Subgroup.mem_top γ) hγ]
      at this
    exact this

end FullAction

end VasiuICM.FiniteLevel.ClopenQuotient



#print axioms VasiuICM.FiniteLevel.ClopenQuotient.isQuotient_p



#print axioms VasiuICM.FiniteLevel.ClopenQuotient.restrictAction

#print axioms VasiuICM.FiniteLevel.ClopenQuotient.restrictPresentation
#print axioms VasiuICM.FiniteLevel.ClopenQuotient.isQuotient_pAll
