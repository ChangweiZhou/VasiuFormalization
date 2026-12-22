import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! Actual contravariant function-field map of a dominant integral-scheme
morphism, with its exact original stalk-specialization square. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g]

lemma dominant_genericPoint :
    g (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, g.denseRange.closure_range] using!
    (genericPoint_spec X).image g.continuous

def dominantFunctionFieldMap : Y.functionField ⟶ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (dominant_genericPoint g))).inv ≫
    g.stalkMap (genericPoint X)

lemma dominantFunctionFieldMap_stalk_square (x : X) :
    Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ (g x))) ≫
      dominantFunctionFieldMap g =
    g.stalkMap x ≫
      X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)) := by
  dsimp only [dominantFunctionFieldMap]
  rw [← Category.assoc]
  simp only [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkSpecializes_comp]
  exact g.stalkSpecializes_stalkMap (genericPoint X) x
    ((genericPoint_spec X).specializes (Set.mem_univ x))

end VasiuICM


#print axioms VasiuICM.dominantFunctionFieldMap_stalk_square
