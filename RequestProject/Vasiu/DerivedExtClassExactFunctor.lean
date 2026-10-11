import RequestProject.Vasiu.DerivedSingleConnectingUnique
import RequestProject.Vasiu.DerivedExtExactFunctorNaturality

/-! # Exact functors preserve the genuine extension class

The mapped derived triangle is transported by the canonical single-complex
comparison. Uniqueness of its connecting morphism identifies its class with
the extension class of the original mapped short exact sequence.
-/

noncomputable section
universe u v u' v' w w'
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Abelian DerivedCategory

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- Actual derived Ext transport takes the short exact extension to its mapped extension. -/
theorem extClass_mapExactFunctor :
    hS.extClass.mapExactFunctor F = (hS.map_of_exact F).extClass := by
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  apply Ext.ext
  rw [Ext.mapExactFunctor_hom, extClass_hom, extClass_hom]
  let e := F.mapDerivedCategorySingleFunctor 0
  let δ := e.inv.app S.X₃ ≫ ShiftedHom.map hS.singleδ F.mapDerivedCategory ≫
    (e.hom.app S.X₁)⟦(1 : ℤ)⟧'
  change δ = (hS.map_of_exact F).singleδ
  apply (hS.map_of_exact F).singleδ_unique δ
  let T := F.mapDerivedCategory.mapTriangle.obj hS.singleTriangle
  refine isomorphic_distinguished T
    (F.mapDerivedCategory.map_distinguished _ hS.singleTriangle_distinguished) _ ?_
  refine Triangle.isoMk _ T (e.app S.X₁).symm (e.app S.X₂).symm
    (e.app S.X₃).symm ?_ ?_ ?_
  · exact e.inv.naturality S.f
  · exact e.inv.naturality S.g
  · change δ ≫ (e.inv.app S.X₁)⟦(1 : ℤ)⟧' =
      e.inv.app S.X₃ ≫ (ShiftedHom.map hS.singleδ F.mapDerivedCategory)
    simp only [δ, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [(shiftFunctor (DerivedCategory D) (1 : ℤ)).map_id]
    simp only [Category.comp_id]

end CategoryTheory.ShortComplex.ShortExact

#print axioms CategoryTheory.ShortComplex.ShortExact.extClass_mapExactFunctor
