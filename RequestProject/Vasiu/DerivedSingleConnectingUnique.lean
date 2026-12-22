import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-! # Uniqueness of the actual single-complex connecting morphism

For a short exact sequence in an abelian category, a distinguished triangle
with its original first two maps has the canonical connecting morphism.
The proof uses full faithfulness in degree zero and the actual epimorphism,
not an assumed uniqueness or cohomology principle.
-/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- The distinguished triangle determines the connecting map on single complexes. -/
theorem singleδ_unique
    (δ : (singleFunctor C 0).obj S.X₃ ⟶ ((singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧)
    (hδ : Triangle.mk ((singleFunctor C 0).map S.f)
      ((singleFunctor C 0).map S.g) δ ∈ distTriang (DerivedCategory C)) :
    δ = hS.singleδ := by
  let G := singleFunctor C 0
  obtain ⟨c, hc₂, hc₃⟩ := complete_distinguished_triangle_morphism
    hS.singleTriangle (Triangle.mk (G.map S.f) (G.map S.g) δ)
    hS.singleTriangle_distinguished hδ (𝟙 _) (𝟙 _) (by simp [G])
  change G.map S.g ≫ c = 𝟙 _ ≫ G.map S.g at hc₂
  simp only [Category.id_comp] at hc₂
  let f : S.X₃ ⟶ S.X₃ := G.preimage c
  have hfmap : G.map f = c := G.map_preimage c
  have hgf : S.g ≫ f = S.g := by
    apply G.map_injective
    rw [G.map_comp, hfmap]
    exact hc₂
  haveI : Epi S.g := hS.epi_g
  have hf : f = 𝟙 _ := (cancel_epi S.g).1 (by simpa using! hgf)
  have hc : c = 𝟙 _ := by
    rw [← hfmap, hf, G.map_id]
    rfl
  change hS.singleδ ≫ (𝟙 _)⟦(1 : ℤ)⟧' = c ≫ δ at hc₃
  simpa only [hc, Functor.map_id, Category.comp_id, Category.id_comp] using! hc₃.symm

end CategoryTheory.ShortComplex.ShortExact

#print axioms CategoryTheory.ShortComplex.ShortExact.singleδ_unique
