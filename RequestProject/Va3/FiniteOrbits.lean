import RequestProject.Va3.FiberOrbit

/-!
# Sections with open stabilisers have finite orbits

For a compact group `G` acting on `X` over `q`, a section over `q⁻¹ W` with open stabiliser has only
finitely many translates. This is the finiteness hypothesis of the scheme of invariants
(`InvariantQuotientScheme`).
-/

namespace VasiuICM.FiberOrbit

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer

universe u

variable {X Y : Scheme.{u}} {G : Type*} [Group G] (σ : G → (X ⟶ X)) (q : X ⟶ Y)
  (hq : ∀ g, σ g ≫ q = q) (hone : σ 1 = 𝟙 X) (hmul : ∀ a b, σ (a * b) = σ b ≫ σ a)

include hone hmul in
/-- **Finite orbits.** -/
theorem finite_range_secMap [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (W : Y.Opens) (b : Γ(X, q ⁻¹ᵁ W)) (hcont : IsOpen {g : G | secMap σ q hq g W b = b}) :
    (Set.range fun g => secMap σ q hq g W b).Finite := by
  set S := {g : G | secMap σ q hq g W b = b}
  have hS1 : (1 : G) ∈ S := by
    change secMap σ q hq 1 W b = b; rw [secMap_one σ q hq hone]; rfl
  have hconst : ∀ s ∈ S, ∀ g, secMap σ q hq (s * g) W b = secMap σ q hq g W b := by
    intro s hs g
    rw [secMap_mul σ q hq hmul, CommRingCat.comp_apply]
    exact congrArg _ hs
  have hopen : ∀ g : G, IsOpen ((· * g) '' S) := fun g =>
    (Homeomorph.mulRight g).isOpenMap _ hcont
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G => (· * g) '' S) hopen
    (fun g _ => Set.mem_iUnion.2 ⟨g, ⟨1, hS1, one_mul g⟩⟩)
  refine (t.finite_toSet.image fun g => secMap σ q hq g W b).subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨g₀, hg₀, s, hs, rfl⟩ : ∃ g₀ ∈ t, ∃ s ∈ S, s * g₀ = g := by
    have := ht (Set.mem_univ g)
    simp only [Set.mem_iUnion] at this
    obtain ⟨g₀, hg₀, s, hs, h⟩ := this
    exact ⟨g₀, hg₀, s, hs, h⟩
  exact ⟨g₀, hg₀, (hconst s hs g₀).symm⟩

end VasiuICM.FiberOrbit
