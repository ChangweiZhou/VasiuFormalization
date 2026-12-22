import RequestProject.Concrete.AdelicLevel
import RequestProject.Concrete.AffineGroupDirectProduct

/-!
# The evaluation topology on represented direct products

For represented affine groups, the canonical equivalence

`(G x H)(A) = G(A) x H(A)`

is a homeomorphism when all three point spaces carry their evaluation
topologies.  Continuity toward the product follows from the two represented
projections.  Continuity in the reverse direction follows by tensor-product
induction: evaluation on a pure tensor is the product of the two factor
evaluations.
-/

namespace VasiuICM
namespace AffineGroupHopf

universe u v w

variable {k : Type u} [CommRing k]
variable {G H : AffineGroupHopf.{u, v} k}
variable {A : Type w} [CommRing A] [Algebra k A]
  [TopologicalSpace A] [IsTopologicalRing A]

noncomputable local instance :
    TopologicalSpace (G.Points A) :=
  Points.evaluationTopology G A

noncomputable local instance :
    TopologicalSpace (H.Points A) :=
  Points.evaluationTopology H A

noncomputable local instance :
    TopologicalSpace ((directProduct G H).Points A) :=
  Points.evaluationTopology (directProduct G H) A

omit [IsTopologicalRing A] in
/-- The two represented projections are jointly continuous for the evaluation
topologies. -/
theorem pointsDirectProductEquiv_continuous_evaluationTopology :
    Continuous (pointsDirectProductEquiv :
      (directProduct G H).Points A → G.Points A × H.Points A) := by
  exact (Hom.pointsMap_continuous_evaluationTopology
      (directProductFst G H)).prodMk
    (Hom.pointsMap_continuous_evaluationTopology
      (directProductSnd G H))

/-- Reconstructing a product point from its two factors is continuous for the
evaluation topologies. -/
theorem pointsDirectProductEquiv_symm_continuous_evaluationTopology :
    Continuous ((pointsDirectProductEquiv :
      (directProduct G H).Points A ≃* G.Points A × H.Points A).symm) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
      simpa using! (continuous_const : Continuous
        (fun _ : G.Points A × H.Points A => (0 : A)))
  | tmul a b =>
      change Continuous (fun p : G.Points A × H.Points A => p.1 a * p.2 b)
      exact ((Points.evaluation_continuous G A a).comp continuous_fst).mul
        ((Points.evaluation_continuous H A b).comp continuous_snd)
  | add x y hx hy =>
      convert hx.add hy using 1
      funext p
      exact map_add (Points.toAlgHom
        ((pointsDirectProductEquiv :
          (directProduct G H).Points A ≃* G.Points A × H.Points A).symm p)) x y

/-- The point equivalence represented by a direct product is a homeomorphism
for evaluation topologies. -/
noncomputable def pointsDirectProductHomeomorph_evaluationTopology :
    (directProduct G H).Points A ≃ₜ G.Points A × H.Points A where
  toEquiv := pointsDirectProductEquiv.toEquiv
  continuous_toFun :=
    pointsDirectProductEquiv_continuous_evaluationTopology
  continuous_invFun :=
    pointsDirectProductEquiv_symm_continuous_evaluationTopology

end AffineGroupHopf
end VasiuICM
