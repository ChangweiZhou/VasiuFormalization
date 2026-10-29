import RequestProject.Vasiu.AffineGroupInnerAlgHom
import Mathlib.Tactic.Group

/-! Algebraic inner conjugation, bundled as an actual bialgebra morphism.
The coalgebra law is tested on the two universal tensor-factor points,
not inferred from real points or from a single Hodge evaluation. -/
noncomputable section
universe u v
open scoped TensorProduct
namespace VasiuICM.AffineGroupHopf
variable {k : Type u} [CommRing k] (G : AffineGroupHopf.{u,v} k) (g : G.Points k)

private theorem innerAlgHom_point (A : Type*) [CommRing A] [Algebra k A]
    (x : G.Points A) :
    Points.ofAlgHom ((Points.toAlgHom x).comp (innerAlgHom G g)) =
      Points.mapAlg G (Algebra.ofId k A) g * x *
        (Points.mapAlg G (Algebra.ofId k A) g)⁻¹ := by
  exact congrArg (Points.ofAlgHom (G := G)) (innerAlgHom_comp G g x)

theorem innerAlgHom_counit :
    (Bialgebra.counitAlgHom k G.Coord).comp (innerAlgHom G g) =
      Bialgebra.counitAlgHom k G.Coord := by
  have h := innerAlgHom_comp G g (1 : G.Points k)
  simp only [mul_one, mul_inv_cancel] at h
  exact h

theorem innerAlgHom_comul :
    (Algebra.TensorProduct.map (innerAlgHom G g) (innerAlgHom G g)).comp
      (Bialgebra.comulAlgHom k G.Coord) =
      (Bialgebra.comulAlgHom k G.Coord).comp (innerAlgHom G g) := by
  let l : G.Points (G.Coord ⊗[k] G.Coord) := Points.ofAlgHom Algebra.TensorProduct.includeLeft
  let r : G.Points (G.Coord ⊗[k] G.Coord) := Points.ofAlgHom Algebra.TensorProduct.includeRight
  let c : G.Points (G.Coord ⊗[k] G.Coord) := Points.mapAlg G (Algebra.ofId k (G.Coord ⊗[k] G.Coord)) g
  have hprod : Points.toAlgHom (l * r) = Bialgebra.comulAlgHom k G.Coord := by
    change (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
      Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)).comp
        (Bialgebra.comulAlgHom k G.Coord) = _
    have he : Algebra.TensorProduct.lift
        (Algebra.TensorProduct.includeLeft : G.Coord →ₐ[k] (G.Coord ⊗[k] G.Coord))
        Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _) = AlgHom.id k (G.Coord ⊗[k] G.Coord) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      simp
    rw [he]
    rfl
  have ht : Points.toAlgHom
      (Points.ofAlgHom ((Points.toAlgHom l).comp (innerAlgHom G g)) *
       Points.ofAlgHom ((Points.toAlgHom r).comp (innerAlgHom G g))) =
      (Algebra.TensorProduct.map (innerAlgHom G g) (innerAlgHom G g)).comp
        (Bialgebra.comulAlgHom k G.Coord) := by
    change (Algebra.TensorProduct.lift
      ((Points.toAlgHom l).comp (innerAlgHom G g))
      ((Points.toAlgHom r).comp (innerAlgHom G g))
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom k G.Coord) = _
    congr 1
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [l, r, Points.toAlgHom, Points.ofAlgHom]
  calc
    _ = Points.toAlgHom
        (Points.ofAlgHom ((Points.toAlgHom l).comp (innerAlgHom G g)) *
         Points.ofAlgHom ((Points.toAlgHom r).comp (innerAlgHom G g))) := ht.symm
    _ = Points.toAlgHom ((c*l*c⁻¹)*(c*r*c⁻¹)) := by
      rw [innerAlgHom_point, innerAlgHom_point]
    _ = Points.toAlgHom (c*(l*r)*c⁻¹) := by congr 1; simp only [mul_assoc, inv_mul_cancel_left]
    _ = (Points.toAlgHom (l*r)).comp (innerAlgHom G g) :=
      (innerAlgHom_comp G g (l*r)).symm
    _ = _ := by rw [hprod]

/-- The actual algebraic group inner conjugation by a base-field point. -/
def innerHom : AffineGroupHopf.Hom G G :=
  BialgHom.ofAlgHom (innerAlgHom G g) (innerAlgHom_counit G g) (innerAlgHom_comul G g)

theorem innerHom_pointsMap (A : Type*) [CommRing A] [Algebra k A]
    (x : G.Points A) :
    Hom.pointsMap (innerHom G g) x =
      Points.mapAlg G (Algebra.ofId k A) g * x *
        (Points.mapAlg G (Algebra.ofId k A) g)⁻¹ :=
  innerAlgHom_point G g A x

#print axioms innerAlgHom_counit
#print axioms innerAlgHom_comul
#print axioms innerHom
#print axioms innerHom_pointsMap
end VasiuICM.AffineGroupHopf
