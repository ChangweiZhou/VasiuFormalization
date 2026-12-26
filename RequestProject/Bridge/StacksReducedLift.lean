import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme

/-!
# Stacks bridge: lifting through a closed immersion from a reduced scheme (Stacks 0356)

The only use of `StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme` in the
repository. A morphism from a reduced scheme lands in a closed immersion as soon as it does so
set-theoretically.
-/

namespace VasiuICM.StacksBridge

open AlgebraicGeometry CategoryTheory

theorem exists_lift_of_range_subset {Y Z W : Scheme} [IsReduced Y] (i : Z ⟶ W)
    [IsClosedImmersion i] (f : Y ⟶ W) (h : Set.range f ⊆ Set.range i) :
    ∃ g : Y ⟶ Z, g ≫ i = f := by
  have hsupp : Set.range f ⊆ (i.ker.support : Set W) := by
    rw [← i.ker.range_subschemeι]
    intro x hx
    obtain ⟨z, rfl⟩ := h hx
    refine ⟨i.toImage z, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun φ : Z ⟶ W => φ z) i.toImage_imageι
  obtain ⟨g', hg'⟩ :=
    (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support i.ker f).2 hsupp
  refine ⟨g' ≫ inv i.toImage, ?_⟩
  rw [Category.assoc, ← hg']
  congr 1
  rw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc]
  exact i.toImage_imageι.symm

end VasiuICM.StacksBridge
