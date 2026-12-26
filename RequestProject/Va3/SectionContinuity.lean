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

end VasiuICM.SectionContinuity
