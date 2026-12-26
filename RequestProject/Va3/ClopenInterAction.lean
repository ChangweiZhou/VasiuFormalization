import RequestProject.Va3.ClopenInterSubscheme
import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# The action on the closed piece `inter W`

If a group `Γ₁` acts on `X` (through `ϕ : Γ₁ →* Γ` and a Hecke action of `Γ`) and every translate of
a member of the family `W` contains another member, the action restricts to `inter W`
(`interAction`).
-/

noncomputable section

namespace VasiuICM.ClopenInter

open AlgebraicGeometry CategoryTheory VasiuICM.FiniteLevel

universe u v w

variable {Γ : Type v} [Group Γ] {Γ₁ : Type w} [Group Γ₁] {S X : Scheme.{u}} {f : X ⟶ S}
  (ρ : HeckeAction Γ f) (ϕ : Γ₁ →* Γ) {ι : Type*} (W : ι → X.Opens)
  (hc : ∀ i, IsClosed ((W i : X.Opens) : Set X))
  (hstab : ∀ γ : Γ₁, ∀ i, ∃ j, ∀ x ∈ (W j : Set X), (ρ (ϕ γ)).toHom.base x ∈ (W i : Set X))

include hc hstab in
theorem range_interι_comp (γ : Γ₁) (i : ι) :
    Set.range (interι W ≫ (ρ (ϕ γ)).toHom) ⊆ (W i : Set X) := by
  obtain ⟨j, hj⟩ := hstab γ i
  rintro _ ⟨z, rfl⟩
  exact hj _ (range_interι_subset W j (hc j) ⟨z, rfl⟩)

/-- The restriction of `ρ (ϕ γ)` to `inter W`. -/
def interHom (γ : Γ₁) : inter W ⟶ inter W :=
  lift W (interι W ≫ (ρ (ϕ γ)).toHom) (range_interι_comp ρ ϕ W hc hstab γ)

@[reassoc (attr := simp)] theorem interHom_ι (γ : Γ₁) :
    interHom ρ ϕ W hc hstab γ ≫ interι W = interι W ≫ (ρ (ϕ γ)).toHom :=
  lift_interι _ _ _

theorem interHom_comp (γ δ : Γ₁) :
    interHom ρ ϕ W hc hstab δ ≫ interHom ρ ϕ W hc hstab γ = interHom ρ ϕ W hc hstab (γ * δ) := by
  rw [← cancel_mono (interι W), Category.assoc, interHom_ι, interHom_ι_assoc, interHom_ι,
    map_mul, map_mul, AutOver.toHom_mul]

theorem interHom_one : interHom ρ ϕ W hc hstab 1 = 𝟙 _ := by
  rw [← cancel_mono (interι W), interHom_ι, map_one, map_one, AutOver.toHom_one, Category.comp_id,
    Category.id_comp]

/-- `interHom` as an automorphism over the base. -/
def interAut (γ : Γ₁) : AutOver (interι W ≫ f) :=
  Aut.of (Over.isoMk
    { hom := interHom ρ ϕ W hc hstab γ
      inv := interHom ρ ϕ W hc hstab γ⁻¹
      hom_inv_id := by rw [interHom_comp, inv_mul_cancel, interHom_one]; rfl
      inv_hom_id := by rw [interHom_comp, mul_inv_cancel, interHom_one]; rfl }
    (by
      change interHom ρ ϕ W hc hstab γ ≫ interι W ≫ f = interι W ≫ f
      rw [interHom_ι_assoc, AutOver.toHom_over]))

@[simp] theorem interAut_toHom (γ : Γ₁) :
    (interAut ρ ϕ W hc hstab γ).toHom = interHom ρ ϕ W hc hstab γ := rfl

/-- **The action of `Γ₁` on `inter W`.** -/
def interAction : HeckeAction Γ₁ (interι W ≫ f) where
  toFun := interAut ρ ϕ W hc hstab
  map_one' := by
    apply AutOver.toHom_injective
    rw [interAut_toHom, AutOver.toHom_one, interHom_one]
  map_mul' γ δ := by
    apply AutOver.toHom_injective
    rw [AutOver.toHom_mul, interAut_toHom, interAut_toHom, interAut_toHom, interHom_comp]

@[reassoc] theorem interAction_ι (γ : Γ₁) :
    (interAction ρ ϕ W hc hstab γ).toHom ≫ interι W = interι W ≫ (ρ (ϕ γ)).toHom :=
  interHom_ι ρ ϕ W hc hstab γ

end VasiuICM.ClopenInter
