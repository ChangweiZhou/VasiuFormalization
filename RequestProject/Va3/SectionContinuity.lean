import RequestProject.Va3.IsGoodOfLevel
import RequestProject.Va3.LevelTowerLimit
import Mathlib.Topology.Sheaves.CommRingCat

/-!
# Open stabilisers of sections of `U` (condition (G5) of the route to `IsGood`)

* `appLE_restrictHom`: on sections, the action of `γ` on the open subscheme `U` is the action of `γ`
  on `M` (the sections of `U` over `O` are those of `M` over `U.ι ''ᵁ O`).
* `exists_extend`: a section over an open `A` extends to `A ⊔ B` when `A ⊓ B = ⊥`.
-/

noncomputable section

namespace VasiuICM.SectionContinuity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits VasiuICM.FiniteLevel
open VasiuICM.FiniteLevel.ClopenQuotient

universe u v

section Restrict

variable {Γ : Type v} [Group Γ] {S M : Scheme.{u}} {f : M ⟶ S} (ρ : HeckeAction Γ f)
  (H : Subgroup Γ) (U : M.Opens)
  (hU : ∀ γ ∈ H, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))

theorem ι_appLE_self (O : (U : Scheme).Opens) (h : O ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ O)) :
    U.ι.appLE (U.ι ''ᵁ O) O h = 𝟙 _ := by
  rw [Scheme.Opens.ι_appLE]
  exact M.presheaf.map_id _

theorem appLE_restrictHom {γ : Γ} (hγ : γ ∈ H) (O : (U : Scheme).Opens)
    (e : O ≤ restrictHom ρ H U hU hγ ⁻¹ᵁ O)
    (e' : U.ι ''ᵁ O ≤ (ρ γ).toHom ⁻¹ᵁ (U.ι ''ᵁ O)) :
    (restrictHom ρ H U hU hγ).appLE O O e = (ρ γ).toHom.appLE (U.ι ''ᵁ O) (U.ι ''ᵁ O) e' := by
  have hc := restrictHom_ι ρ H U hU hγ
  have h0 : O ≤ U.ι ⁻¹ᵁ (U.ι ''ᵁ O) := fun x hx => ⟨x, hx, rfl⟩
  have h2 := Scheme.Hom.appLE_comp_appLE (restrictHom ρ H U hU hγ) U.ι (U.ι ''ᵁ O) O O h0 e
  have h3 := Scheme.Hom.appLE_comp_appLE U.ι (ρ γ).toHom (U.ι ''ᵁ O) (U.ι ''ᵁ O) O e' h0
  have h4 := h2.trans ((GeometricQuotient.appLE_congr' hc _ _ _ _).trans h3.symm)
  rw [ι_appLE_self] at h4
  exact (Category.id_comp _).symm.trans (h4.trans (Category.comp_id _))

end Restrict

/-- **Extension by zero across a disjoint open.** -/
theorem exists_extend {X : Scheme.{u}} (A B : X.Opens) (hAB : A ⊓ B = ⊥) (b : Γ(X, A)) :
    ∃ s : Γ(X, A ⊔ B), X.presheaf.map (homOfLE le_sup_left).op s = b := by
  have hsub : Subsingleton (X.sheaf.obj.obj (Opposite.op (A ⊓ B))) := by
    rw [hAB]; exact (inferInstance : Subsingleton Γ(X, ⊥))
  let x : RingHom.eqLocus
      (RingHom.comp (X.sheaf.obj.map (homOfLE inf_le_left : A ⊓ B ⟶ A).op).hom
        (RingHom.fst (X.sheaf.obj.obj <| Opposite.op A) (X.sheaf.obj.obj <| Opposite.op B)))
      (RingHom.comp (X.sheaf.obj.map (homOfLE inf_le_right : A ⊓ B ⟶ B).op).hom
        (RingHom.snd (X.sheaf.obj.obj <| Opposite.op A) (X.sheaf.obj.obj <| Opposite.op B))) :=
    ⟨(b, 0), Subsingleton.elim _ _⟩
  exact ⟨(X.sheaf.objSupIsoProdEqLocus A B).inv x,
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst X.sheaf A B x⟩

section Main

open VasiuICM.FiniteLevel.InducedQuotient

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Γ₁ : Type}
  [Group Γ₁] {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
  (K₁ : Subgroup Γ₁) [TopologicalSpace K₁] [IsTopologicalGroup K₁]
  (K₂ : CompactOpenSubgroup Γ) (hK : K₁.map ϕ ≤ K₂.toSubgroup)
  (hWc₂ : IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))

/-- The points of `U` over an open of the image piece. -/
theorem mem_image_preimage_iff (W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens) (x : M) :
    x ∈ U.ι ''ᵁ (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W) ↔
      x ∈ U ∧ (D K₂).proj x ∈ (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
        (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι ''ᵁ W := by
  have hq : ∀ z : (U : Scheme), (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι
        (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient z) = (D K₂).proj (U.ι z) := fun z => by
    rw [← Scheme.Hom.comp_apply, qU_ι, Scheme.Hom.comp_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · exact z.2
    · have h' : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
          (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι
            (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient z) ∈
          (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
            (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient).ι ''ᵁ W := ⟨_, hz, rfl⟩
      exact hq z ▸ h'
  · rintro ⟨hxU, hx⟩
    obtain ⟨z, rfl⟩ : x ∈ Set.range U.ι := by rw [Scheme.Opens.range_ι]; exact hxU
    refine ⟨z, ?_, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hx
    have hwz : w = qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient z :=
      (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂ (translates_stable ρ U K₂.toSubgroup)
        (D K₂).isQuotient).ι.isOpenEmbedding.injective (hwe.trans (hq z).symm)
    change qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient z ∈ (W : Set _)
    rw [← hwz]; exact hw

end Main

section Stab

variable {X Y : Scheme.{u}} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (σ : G → (X ⟶ X)) (q : X ⟶ Y) (hq : ∀ g, σ g ≫ q = q) (hone : σ 1 = 𝟙 X)
  (hmul : ∀ a b, σ (a * b) = σ b ≫ σ a)

/-- The stabiliser of a section. -/
def stab (W : Y.Opens) (b : Γ(X, q ⁻¹ᵁ W)) : Subgroup G where
  carrier := {k | InvarianceTransfer.secMap σ q hq k W b = b}
  one_mem' := by
    change InvarianceTransfer.secMap σ q hq 1 W b = b
    rw [FiberOrbit.secMap_one σ q hq hone]; rfl
  mul_mem' := by
    intro a c ha hc
    change InvarianceTransfer.secMap σ q hq (a * c) W b = b
    rw [FiberOrbit.secMap_mul σ q hq hmul]
    change InvarianceTransfer.secMap σ q hq c W (InvarianceTransfer.secMap σ q hq a W b) = b
    rw [show InvarianceTransfer.secMap σ q hq a W b = b from ha]; exact hc
  inv_mem' := by
    intro a ha
    change InvarianceTransfer.secMap σ q hq a⁻¹ W b = b
    have h := FiberOrbit.secMap_mul σ q hq hmul a a⁻¹ W
    rw [mul_inv_cancel, FiberOrbit.secMap_one σ q hq hone] at h
    have h2 := congrArg (fun φ => φ b) h
    change b = InvarianceTransfer.secMap σ q hq a⁻¹ W (InvarianceTransfer.secMap σ q hq a W b)
      at h2
    rw [show InvarianceTransfer.secMap σ q hq a W b = b from ha] at h2
    exact h2.symm

end Stab

section Hcont

open VasiuICM.FiniteLevel.InducedQuotient

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Γ₁ : Type}
  [Group Γ₁] {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  (ϕ : Γ₁ →* Γ) (U : M.Opens)
  (hU : ∀ γ ∈ ϕ.range, ∀ x ∈ (U : Set M), (ρ γ).toHom.base x ∈ (U : Set M))
  (K₁ : Subgroup Γ₁) [TopologicalSpace K₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [TotallyDisconnectedSpace K₁]
  (K₂ : CompactOpenSubgroup Γ) (hK : K₁.map ϕ ≤ K₂.toSubgroup)
  (hWc₂ : IsClosed ((translates ρ U K₂.toSubgroup : M.Opens) : Set M))

/-- **Open stabilisers (G5).** Sections of `U` over preimages of opens of its image piece of `M/K₂`
have open stabilisers in `K₁`, when `M` is the limit of its levels with affine transitions and
`ϕ` is continuous on `K₁`. -/
theorem qU_isOpen_stab (hUc : IsClosed (U : Set M)) (hlim : IsLimitOfAllLevels D)
    [hA : ∀ {i j : LevelsBelow K₂} (h : i ⟶ j), IsAffineHom ((belowLevelDiagram D K₂).map h)]
    (hϕc : Continuous (fun k : K₁ => ϕ k))
    (W : (V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
      (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient : Scheme).Opens)
    (hW : IsAffineOpen W)
    (b : Γ((U : Scheme), qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W)) :
    IsOpen {k : K₁ | InvarianceTransfer.secMap
      (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
      (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
      (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
      k W b = b} := by
  -- the opens of `M`
  let Vo := V ρ K₂.toSubgroup (translates ρ U K₂.toSubgroup) hWc₂
    (translates_stable ρ U K₂.toSubgroup) (D K₂).isQuotient
  let O := qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient ⁻¹ᵁ W
  let OM : M.Opens := U.ι ''ᵁ O
  let W₂ : (D K₂).Q.Opens := Vo.ι ''ᵁ W
  let B : M.Opens := (D K₂).proj ⁻¹ᵁ W₂
  let C : M.Opens := ⟨(U : Set M)ᶜ, hUc.isOpen_compl⟩ ⊓ B
  have hmem := mem_image_preimage_iff D U K₂ hWc₂ W
  have hOMB : OM ⊔ C = B := by
    ext x
    change x ∈ OM ∨ x ∈ C ↔ x ∈ B
    rw [hmem]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      by_cases hx : x ∈ U
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdisj : OM ⊓ C = ⊥ := by
    ext x
    change x ∈ OM ∧ x ∈ C ↔ False
    rw [hmem]
    exact ⟨fun ⟨⟨hU', _⟩, hc, _⟩ => hc hU', False.elim⟩
  have hOMleB : OM ≤ B := hOMB ▸ le_sup_left
  obtain ⟨s, hs⟩ := SectionContinuity.exists_extend OM C hdisj b
  let sB : Γ(M, B) := M.presheaf.map (eqToHom hOMB.symm).op s
  have hb : M.presheaf.map (homOfLE hOMleB).op sB = b := by
    rw [← hs]
    simp only [sB]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  -- the level fixing `sB`
  have hW₂ : IsAffineOpen W₂ := hW.image_of_isOpenImmersion _
  obtain ⟨j, hji, hfix⟩ := exists_level_fixing_section (D := D) (H₀ := K₂) hlim
    ⟨K₂, le_rfl⟩ W₂ hW₂ (B.topIso.inv sB)
  have hfixB : ∀ k (hk : k ∈ j.1.toSubgroup) (e : B ≤ (ρ k).toHom ⁻¹ᵁ B),
      (ρ k).toHom.appLE B B e sB = sB := by
    intro k hk e
    have h1 := hfix k hk
    dsimp only [Scheme.Hom.appTop] at h1
    rw [Scheme.Hom.resLE_app_top] at h1
    simp only [CommRingCat.comp_apply] at h1
    rw [← CommRingCat.comp_apply B.topIso.inv B.topIso.hom, Iso.inv_hom_id,
      CommRingCat.id_apply] at h1
    exact (ConcreteCategory.bijective_of_isIso B.topIso.inv).1 h1
  -- the open subgroup inside the stabiliser
  let N : Subgroup K₁ := j.1.toSubgroup.comap (ϕ.comp K₁.subtype)
  have hN : IsOpen (N : Set K₁) := j.1.isOpen.preimage hϕc
  have hNS : N ≤ stab (GeometricLevelQuotient.τ (restrictActionVia ρ ϕ U hU) K₁)
      (qU ρ U K₂.toSubgroup hWc₂ (D K₂).isQuotient)
      (fun k => qU_invariant ρ ϕ U hU K₁ K₂.toSubgroup hWc₂ (D K₂).isQuotient hK k.1 k.2)
      (GeometricLevelQuotient.τ_one _ _) (GeometricLevelQuotient.τ_mul _ _) W b := by
    intro k hk
    have heB : B ≤ (ρ (ϕ k.1)).toHom ⁻¹ᵁ B := by
      rw [← Scheme.Hom.comp_preimage, (D K₂).isQuotient.invariant _ (hK ⟨k.1, k.2, rfl⟩)]
    have heOM : OM ≤ (ρ (ϕ k.1)).toHom ⁻¹ᵁ OM := by
      intro x hx
      change (ρ (ϕ k.1)).toHom x ∈ OM
      change x ∈ OM at hx
      rw [hmem] at hx ⊢
      exact ⟨hU _ ⟨k.1, rfl⟩ _ hx.1, heB hx.2⟩
    have hmr : ϕ k.1 ∈ ϕ.range := ϕ.mem_range.2 ⟨k.1, rfl⟩
    have eO : O ≤ restrictHom ρ ϕ.range U hU hmr ⁻¹ᵁ O := by
      intro x hx
      obtain ⟨y, hy, hyeq⟩ := heOM (show U.ι x ∈ OM from ⟨x, hx, rfl⟩)
      have hι : U.ι (restrictHom ρ ϕ.range U hU hmr x) = (ρ (ϕ k.1)).toHom (U.ι x) := by
        rw [← Scheme.Hom.comp_apply, restrictHom_ι, Scheme.Hom.comp_apply]
      have : y = restrictHom ρ ϕ.range U hU hmr x :=
        U.ι.isOpenEmbedding.injective (hyeq.trans hι.symm)
      change restrictHom ρ ϕ.range U hU hmr x ∈ (O : Set _)
      rw [← this]; exact hy
    have key : (restrictHom ρ ϕ.range U hU hmr).appLE O O eO b = b := by
      rw [appLE_restrictHom ρ ϕ.range U hU hmr O eO heOM]
      have h1 := Scheme.Hom.map_appLE (ρ (ϕ k.1)).toHom heOM (homOfLE hOMleB).op
      have h2 := Scheme.Hom.appLE_map (ρ (ϕ k.1)).toHom heB (homOfLE hOMleB).op
      have e3 := congrArg (fun φ => φ sB) (h1.trans h2.symm)
      simp only [CommRingCat.comp_apply] at e3
      rw [hfixB (ϕ k.1) hk heB, hb] at e3
      exact e3
    exact key
  exact Subgroup.isOpen_mono hNS hN

end Hcont

end VasiuICM.SectionContinuity
