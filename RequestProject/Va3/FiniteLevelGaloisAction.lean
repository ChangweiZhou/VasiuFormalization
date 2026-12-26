import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# The action of `K` on a finite level `M/K'` for `K' ⊴ K`

For levels `K' ≤ K` with `K'` normal in `K`, every `k ∈ K` acts on `M/K'`: the morphism
`M → M → M/K'` (act by `k`, then project) is `K'`-invariant, so it factors through `M/K'`. This
action commutes with the projection and is trivial over `M/K`. It is the finite group `K/K'`
acting on `M/K' → M/K` (step (i) of input (L6) on the IsGood route).
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ)
  {K K' : CompactOpenSubgroup Γ} (hle : K'.toSubgroup ≤ K.toSubgroup)
  (hnorm : ∀ k ∈ K.toSubgroup, ∀ γ ∈ K'.toSubgroup, k * γ * k⁻¹ ∈ K'.toSubgroup)

include hnorm in
theorem act_proj_invariant {k : Γ} (hk : k ∈ K.toSubgroup) :
    ∀ γ ∈ K'.toSubgroup, (ρ γ).toHom ≫ (ρ k).toHom ≫ (D K').proj = (ρ k).toHom ≫ (D K').proj := by
  intro γ hγ
  have h1 : (ρ γ).toHom ≫ (ρ k).toHom = (ρ (k * γ)).toHom := by
    rw [map_mul, AutOver.toHom_mul]
  have h2 : k * γ = (k * γ * k⁻¹) * k := by group
  rw [← Category.assoc, h1, h2, map_mul, AutOver.toHom_mul, Category.assoc,
    (D K').isQuotient.invariant _ (hnorm k hk γ hγ)]

/-- The action of `k ∈ K` on `M/K'`. -/
def levelAct {k : Γ} (hk : k ∈ K.toSubgroup) : (D K').Q ⟶ (D K').Q :=
  (D K').isQuotient.desc ((ρ k).toHom ≫ (D K').proj) (act_proj_invariant D hnorm hk)

@[reassoc (attr := simp)]
theorem proj_levelAct {k : Γ} (hk : k ∈ K.toSubgroup) :
    (D K').proj ≫ levelAct D hnorm hk = (ρ k).toHom ≫ (D K').proj :=
  (D K').isQuotient.proj_desc _ _

include hle in
/-- The action is trivial over `M/K`. -/
@[reassoc]
theorem levelAct_transition {k : Γ} (hk : k ∈ K.toSubgroup) :
    levelAct D hnorm hk ≫ D.transition hle = D.transition hle := by
  refine (D K').isQuotient.hom_ext ?_
  rw [proj_levelAct_assoc, FiniteLevelSystem.proj_transition]
  exact (D K).isQuotient.invariant k hk

/-- Elements of `K'` act trivially. -/
theorem levelAct_of_mem {k : Γ} (hk : k ∈ K.toSubgroup) (hk' : k ∈ K'.toSubgroup) :
    levelAct D hnorm hk = 𝟙 _ := by
  refine (D K').isQuotient.hom_ext ?_
  rw [proj_levelAct, (D K').isQuotient.invariant k hk', Category.comp_id]

end VasiuICM.FiniteLevel
