import RequestProject.Va3.InvarianceTransfer

/-!
# Geometric-quotient conditions can be checked on a basis of the target

For `q : X ⟶ Y` and endomorphisms `σ i` of `X` over `q`, the three section conditions of a geometric
quotient (injectivity of `q.app`, open stabilisers, invariant sections pulled back) hold over every
(quasi-compact) open of `Y` once they hold over the members of a basis `𝔅` of `Y`
(`app_injective_of_basis`, `exists_app_of_basis`, `isOpen_stab_of_basis`). Used for OPEN-10: the base
change of a level projection along `O → O'` is checked on basic opens of affine products.
-/

noncomputable section

namespace VasiuICM.GeometricBasis

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite VasiuICM.InvarianceTransfer

universe u

variable {X Y : Scheme.{u}} {ι : Type*} (σ : ι → (X ⟶ X)) (q : X ⟶ Y) (hq : ∀ i, σ i ≫ q = q)

theorem res_secMap (i : ι) {V W : Y.Opens} (h : V ≤ W) (b : Γ(X, q ⁻¹ᵁ W)) :
    X.presheaf.map (homOfLE (q.preimage_mono h)).op (secMap σ q hq i W b) =
      secMap σ q hq i V (X.presheaf.map (homOfLE (q.preimage_mono h)).op b) := by
  simp only [secMap]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

theorem res_app {V W : Y.Opens} (h : V ≤ W) (a : Γ(Y, W)) :
    X.presheaf.map (homOfLE (q.preimage_mono h)).op (q.app W a) =
      q.app V (Y.presheaf.map (homOfLE h).op a) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.appLE_eq_app,
    ← Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Sections of `X` over `q⁻¹ W` agreeing over the preimages of a cover of `W` agree. -/
theorem eq_of_cover {κ : Type*} (V : κ → Y.Opens) {W : Y.Opens} (hV : ∀ k, V k ≤ W)
    (hcov : W ≤ iSup V) (s t : Γ(X, q ⁻¹ᵁ W))
    (h : ∀ k, X.presheaf.map (homOfLE (q.preimage_mono (hV k))).op s =
      X.presheaf.map (homOfLE (q.preimage_mono (hV k))).op t) : s = t := by
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun k => q ⁻¹ᵁ V k) (q ⁻¹ᵁ W)
    (fun k => homOfLE (q.preimage_mono (hV k))) ?_ s t h
  intro x hx
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (hcov hx)
  exact Opens.mem_iSup.2 ⟨k, hk⟩

variable (𝔅 : Set Y.Opens) (h𝔅 : ∀ (W : Y.Opens) (y : Y), y ∈ W → ∃ V ∈ 𝔅, y ∈ V ∧ V ≤ W)

/-- The members of `𝔅` inside `W`. -/
abbrev J (W : Y.Opens) : Type u := {V : Y.Opens // V ∈ 𝔅 ∧ V ≤ W}

include h𝔅 in
theorem cover (W : Y.Opens) : W ≤ ⨆ j : J 𝔅 W, j.1 := by
  intro y hy
  obtain ⟨V, hV, hyV, hVW⟩ := h𝔅 W y hy
  exact Opens.mem_iSup.2 ⟨⟨V, hV, hVW⟩, hyV⟩

include h𝔅 in
/-- **Injectivity of `q.app` on a basis gives it on every open.** -/
theorem app_injective_of_basis (hinj : ∀ V ∈ 𝔅, Function.Injective (q.app V)) (W : Y.Opens) :
    Function.Injective (q.app W) := by
  intro a₁ a₂ h
  refine TopCat.Sheaf.eq_of_locally_eq' Y.sheaf (fun j : J 𝔅 W => j.1) W (fun j => homOfLE j.2.2)
    (cover 𝔅 h𝔅 W) a₁ a₂ fun j => hinj j.1 j.2.1 ?_
  change q.app j.1 (Y.presheaf.map (homOfLE j.2.2).op a₁) = q.app j.1 (Y.presheaf.map (homOfLE j.2.2).op a₂)
  rw [← res_app q j.2.2, ← res_app q j.2.2, h]

include h𝔅 in
/-- **Invariant sections are pulled back over every open once they are over a basis.** -/
theorem exists_app_of_basis (hinj : ∀ V ∈ 𝔅, Function.Injective (q.app V))
    (hinv : ∀ V ∈ 𝔅, ∀ b : Γ(X, q ⁻¹ᵁ V), (∀ i, secMap σ q hq i V b = b) → ∃ a : Γ(Y, V), q.app V a = b)
    (W : Y.Opens) (b : Γ(X, q ⁻¹ᵁ W)) (hb : ∀ i, secMap σ q hq i W b = b) :
    ∃ a : Γ(Y, W), q.app W a = b := by
  have hj : ∀ j : J 𝔅 W, ∃ a : Γ(Y, j.1),
      q.app j.1 a = X.presheaf.map (homOfLE (q.preimage_mono j.2.2)).op b := fun j =>
    hinv j.1 j.2.1 _ fun i => by rw [← res_secMap σ q hq i j.2.2, hb]
  choose aj haj using hj
  have hcompat : TopCat.Presheaf.IsCompatible Y.presheaf (fun j : J 𝔅 W => j.1) aj := by
    intro j k
    apply app_injective_of_basis q 𝔅 h𝔅 hinj
    change q.app _ (Y.presheaf.map (homOfLE inf_le_left).op (aj j)) =
      q.app _ (Y.presheaf.map (homOfLE inf_le_right).op (aj k))
    rw [← res_app, ← res_app, haj, haj, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl
  obtain ⟨a, ha, -⟩ := Y.sheaf.existsUnique_gluing' (fun j : J 𝔅 W => j.1) W (fun j => homOfLE j.2.2)
    (cover 𝔅 h𝔅 W) aj hcompat
  refine ⟨a, eq_of_cover q (fun j : J 𝔅 W => j.1) (fun j => j.2.2) (cover 𝔅 h𝔅 W) _ _ fun j => ?_⟩
  rw [res_app q j.2.2, ← haj j]
  exact congrArg (q.app j.1) (ha j)

include h𝔅 in
/-- **Open stabilisers over a basis give open stabilisers over every quasi-compact open.** -/
theorem isOpen_stab_of_basis [TopologicalSpace ι]
    (hcont : ∀ V ∈ 𝔅, ∀ b : Γ(X, q ⁻¹ᵁ V), IsOpen {i | secMap σ q hq i V b = b})
    (W : Y.Opens) (hW : IsCompact (W : Set Y)) (b : Γ(X, q ⁻¹ᵁ W)) :
    IsOpen {i | secMap σ q hq i W b = b} := by
  classical
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun j : J 𝔅 W => (j.1 : Set Y)) (fun j => j.1.isOpen)
    (fun y hy => by
      obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (cover 𝔅 h𝔅 W hy)
      exact Set.mem_iUnion.2 ⟨j, hj⟩)
  have heq : {i | secMap σ q hq i W b = b} =
      ⋂ j ∈ t, {i | secMap σ q hq i j.1 (X.presheaf.map (homOfLE (q.preimage_mono j.2.2)).op b) =
        X.presheaf.map (homOfLE (q.preimage_mono j.2.2)).op b} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h j _
      rw [← res_secMap σ q hq i j.2.2, h]
    · intro h
      refine eq_of_cover q (fun j : t => j.1.1) (fun j => j.1.2.2) ?_ _ _ fun j => ?_
      · intro y hy
        obtain ⟨j, hjt, hyj⟩ := Set.mem_iUnion₂.1 (ht hy)
        exact Opens.mem_iSup.2 ⟨⟨j, hjt⟩, hyj⟩
      · rw [res_secMap σ q hq i j.1.2.2]; exact h j.1 j.2
  rw [heq]
  exact isOpen_biInter_finset fun j _ => hcont j.1 j.2.1 _

end VasiuICM.GeometricBasis
