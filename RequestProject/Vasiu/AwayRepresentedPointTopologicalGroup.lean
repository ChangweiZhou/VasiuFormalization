import RequestProject.Vasiu.StandardModularGL2AwayFromPLevel
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Ring.Basic

/-! Group continuity for the EXISTING coordinate-evaluation
topology. No topology replacement or transport through a new carrier occurs.
Multiplication uses the finite tensor expression of comultiplication; inversion
is evaluation at the antipode. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
universe u v w
namespace AffineGroupHopf.Points
variable {k : Type u} [CommRing k] (G : AffineGroupHopf.{u,v} k)
  (A : Type w) [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A]
local instance evaluationPointTopology : TopologicalSpace (G.Points A) := evaluationTopology G A

 theorem evaluationTensor_continuous
    (t : G.Coord ⊗[k] G.Coord) :
    Continuous (fun z : G.Points A × G.Points A =>
      (LinearMap.mul' k A)
        (TensorProduct.map (coordLinearMap z.1) (coordLinearMap z.2) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using! (continuous_const : Continuous (fun _ : G.Points A × G.Points A => (0 : A)))
  | tmul x y =>
    simpa only [TensorProduct.map_tmul, LinearMap.mul'_apply, coordLinearMap_apply] using!
      ((evaluation_continuous G A x).comp continuous_fst).mul
        ((evaluation_continuous G A y).comp continuous_snd)
  | add t s ht hs => simpa only [map_add] using! ht.add hs

 theorem evaluationTopology_continuous_mul :
    Continuous (fun z : G.Points A × G.Points A => z.1 * z.2) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro x
  change Continuous (fun z : G.Points A × G.Points A => (z.1 * z.2) x)
  simp only [mul_apply]
  exact evaluationTensor_continuous G A (Coalgebra.comul (R := k) x)

 theorem evaluationTopology_continuous_inv :
    Continuous (fun g : G.Points A => g⁻¹) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro x
  change Continuous (fun g : G.Points A => (g⁻¹) x)
  simpa only [inv_apply] using! evaluation_continuous G A (HopfAlgebra.antipode k x)

 theorem evaluationTopology_isTopologicalGroup : IsTopologicalGroup (G.Points A) where
  continuous_mul := evaluationTopology_continuous_mul G A
  continuous_inv := evaluationTopology_continuous_inv G A

end AffineGroupHopf.Points

variable (p : ℕ) (hp : p.Prime)
local instance originalAwayRepresentedTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

 theorem awayRepresentedPoint_isTopologicalGroup :
    IsTopologicalGroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  AffineGroupHopf.Points.evaluationTopology_isTopologicalGroup
    GeneralLinearTwoAwayFromPGroup (RationalAwayFromPAdeleRing p hp)

end VasiuICM
#print axioms VasiuICM.AffineGroupHopf.Points.evaluationTopology_isTopologicalGroup
#print axioms VasiuICM.awayRepresentedPoint_isTopologicalGroup
