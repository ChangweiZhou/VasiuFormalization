import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/- Narrow durable extraction: ChangweiZhou/arithmetic-cohomology
03b36f2e8cb87677f89b0db236195dbfa1380832,
RequestProject/BaseLinear/CechNaturality.lean, Git blob
14569cbb6c547560f25b162f01f603fcb6d5ec8b.
Donor source has no separate copyright header. -/
noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Pretriangulated DerivedCategory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

theorem extClass_naturality {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (φ : S ⟶ S') :
    hS.extClass.comp (Abelian.Ext.mk₀ φ.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ φ.τ₃).comp hS'.extClass (zero_add 1) := by
  letI := HasDerivedCategory.standard C
  ext
  simp only [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
  obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hS'.singleTriangle_distinguished
    ((singleFunctor C 0).map φ.τ₁) ((singleFunctor C 0).map φ.τ₂)
    (by simp [← Functor.map_comp, φ.comm₁₂])
  let c' : hS.singleTriangle.obj₃ ⟶ hS'.singleTriangle.obj₃ := (singleFunctor C 0).map φ.τ₃
  have hc : c = c' := by
    rw [← sub_eq_zero]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hS.singleTriangle_distinguished (c - c') (by
      simp only [Preadditive.comp_sub, hc1, c']
      simp [← Functor.map_comp, φ.comm₂₃])
    rw [hg]
    have : g = 0 := by
      dsimp at g
      have : TStructure.t.IsLE (((singleFunctor C 0).obj S.X₁)⟦(1:ℤ)⟧) (-1) :=
        TStructure.t.isLE_shift _ 0 1 (-1)
      exact TStructure.t.zero g (-1) 0
    rw [this, comp_zero]
  subst hc
  simpa [c'] using! hc2


end VasiuICM


#print axioms VasiuICM.extClass_naturality
