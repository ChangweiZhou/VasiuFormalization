import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Translating a genuinely flat diagonal by an actual automorphism preserves
flatness. This is an equality of scheme maps, not a geometric-point argument. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM

theorem flatDiagonal_automorphismGraph_flat {X Y : Scheme.{u}}
    (p : X ⟶ Y) [Flat (pullback.diagonal p)]
    (a : X ⟶ X) [IsIso a] (ha : a ≫ p = p) :
    Flat (pullback.lift (𝟙 X) a (by simpa only [Category.id_comp] using! ha.symm)) := by
  let m := pullback.map p p p p (𝟙 X) a (𝟙 Y)
    (by simp only [Category.comp_id,Category.id_comp])
    (by simpa only [Category.comp_id] using! ha.symm)
  have he : pullback.lift (𝟙 X) a (by simpa only [Category.id_comp] using! ha.symm) =
      pullback.diagonal p ≫ m := by
    apply pullback.hom_ext <;> simp [m,Category.assoc]
  letI : IsIso m := by dsimp [m]; infer_instance
  rw [he]
  infer_instance

end VasiuICM
#print axioms VasiuICM.flatDiagonal_automorphismGraph_flat
