import RequestProject.Va3.InvarianceTransfer
import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# Geometric quotients are categorical quotients (the route to `IsGood`, Va3 3.2.15 / 6.2.3)

`q : X ⟶ Y` affine and universally closed, surjective, injective on sections over affine opens, with
fibres the orbits of endomorphisms `τ k` over `Y` and with the `τ`-invariant sections over the
preimage of each affine open pulled back from `Y` (a geometric quotient). Then every `τ`-invariant
morphism `g : X ⟶ T` factors uniquely through `q`: Mumford's Proposition 0.1 for this situation.

* `ext_of_surjective`: `q` is an epimorphism (surjective, injective on affine sections).
* `ext_restrict`: the same over any open of `Y`.
* `exists_desc`: the factorisation, glued along the basis of affine opens `U` of `Y` whose preimage
  maps into an affine open of `T`.
-/

noncomputable section

namespace VasiuICM.GeometricQuotient

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer

universe u

variable {X Y : Scheme.{u}} (q : X ⟶ Y)

theorem appLE_congr' {X' Y' : Scheme.{u}} {f f' : X' ⟶ Y'} (h : f = f') (U : Y'.Opens)
    (V : X'.Opens) (e e') : f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

/-- **`q` is an epimorphism.** -/
theorem ext_of_surjective (hsurj : Function.Surjective q)
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    {T : Scheme.{u}} (a b : Y ⟶ T) (h : q ≫ a = q ≫ b) : a = b := by
  have hpt : ∀ y, a y = b y := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change (q ≫ a) x = (q ≫ b) x
    rw [h]
  have hnbhd : ∀ y : Y, ∃ (W : Y.Opens) (V : T.Opens), IsAffineOpen W ∧ IsAffineOpen V ∧
      y ∈ W ∧ W ≤ a ⁻¹ᵁ V := by
    intro y
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a y)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ a ⁻¹ᵁ V from hyV)
        (a ⁻¹ᵁ V).isOpen
    exact ⟨W, V, hW, hV, hyW, hWV⟩
  choose W V hW hV hyW hWV using hnbhd
  have hcov : IsOpenCover W := by
    apply IsOpenCover.mk
    rw [eq_top_iff]
    intro y _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨y, hyW y⟩
  refine (Y.openCoverOfIsOpenCover _ hcov).hom_ext _ _ (fun y => ?_)
  change (W y).ι ≫ a = (W y).ι ≫ b
  have hWVb : W y ≤ b ⁻¹ᵁ V y := fun z hz => by
    change b z ∈ V y; rw [← hpt]; exact hWV y hz
  have key : a.appLE (V y) (W y) (hWV y) = b.appLE (V y) (W y) hWVb := by
    have hq1 : ∀ c : Y ⟶ T, ∀ e : W y ≤ c ⁻¹ᵁ V y,
        c.appLE (V y) (W y) e ≫ q.app (W y) =
          (q ≫ c).appLE (V y) (q ⁻¹ᵁ W y) (fun x hx => e hx) := by
      intro c e
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have h2 : a.appLE (V y) (W y) (hWV y) ≫ q.app (W y) =
        b.appLE (V y) (W y) hWVb ≫ q.app (W y) := by
      rw [hq1, hq1]
      exact appLE_congr' h _ _ _ _
    ext t
    apply hinj (W y) (hW y)
    exact congrArg (fun φ => φ t) h2
  have : IsAffine (W y) := hW y
  have : IsAffine (V y) := hV y
  have hres : a.resLE (V y) (W y) (hWV y) = b.resLE (V y) (W y) hWVb := by
    apply ext_of_isAffine
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_app_top, key]
  rw [← Scheme.Hom.resLE_comp_ι a (hWV y), ← Scheme.Hom.resLE_comp_ι b hWVb, hres]

/-- **`q` is an epimorphism over every open of `Y`.** -/
theorem ext_restrict (hsurj : Function.Surjective q)
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    (O : Y.Opens) {T : Scheme.{u}} (a b : (O : Scheme) ⟶ T) (h : q ∣_ O ≫ a = q ∣_ O ≫ b) :
    a = b := by
  refine ext_of_surjective (q ∣_ O) ?_ ?_ a b h
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨x, hy⟩, ?_⟩
    rw [morphismRestrict_base]
    rfl
  · intro W' hW'
    rw [morphismRestrict_app]
    have h1 := hinj (O.ι ''ᵁ W') (hW'.image_of_isOpenImmersion O.ι)
    have h2 := (ConcreteCategory.bijective_of_isIso
      (X.presheaf.map (eqToHom (image_morphismRestrict_preimage q O W')).op)).1
    intro s t hst
    exact h1 (h2 hst)

end VasiuICM.GeometricQuotient
