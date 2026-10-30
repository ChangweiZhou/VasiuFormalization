import RequestProject.Crystalline.MultiplicationByN
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! Pure morphism arithmetic, avoiding expansion of relative section powers. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (g : T ⟶ S)

theorem graph_mulByN_projection (P : T ⟶ G.carrier) (hP : P ≫ G.hom = g) (k : ℕ) :
    (graphOver G.hom P hP ≫ (G.baseChange g).mulByN k) ≫ pullback.fst G.hom g =
      P ≫ G.mulByN k := by
  rw [Category.assoc,G.mulByN_baseChange,← Category.assoc,graphOver_fst]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.graph_mulByN_projection
