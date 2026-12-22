import RequestProject.Concrete.AdelicLevel

/-!
# The points of an affine group over a topological ring form a topological group

Informal source reference: `Va3_src/Va3_2003.tex`, §2.1, where the ambient
finite-adelic group `G(𝔸_f)` is used as a locally compact, totally
disconnected **topological group**.

The topology used throughout this development on the `A`-points of an affine
group `G` is the coordinate-evaluation topology
`AffineGroupHopf.Points.evaluationTopology G A`, the topology induced by all
evaluations `G(A) → A`.  This module proves, for an arbitrary commutative
topological ring `A`, that this topology makes `G(A)` a topological group.  So
the hypothesis "[Va3, §2.1]: the ambient group is a topological group" is not
an assumption at any index of this development: it is a theorem.

The proof is the classical one.  Multiplication of points is convolution
against the comultiplication, `(f * g) x = m_A ((f ⊗ g)(Δ x))`, so for each
coordinate `x` the map `(f, g) ↦ (f * g) x` is a finite sum of products
`f a · g b`; continuity therefore follows by induction on the tensor `Δ x`,
using continuity of addition and multiplication of `A`.  Inversion is
`f ↦ f ∘ S` for the antipode `S`, which is a single coordinate evaluation.

The same description of the topology gives
`totallyDisconnectedSpace_evaluationTopology`: the points are a subspace of a
product of copies of `A`, so they are totally disconnected whenever `A` is.
-/

namespace VasiuICM

namespace AffineGroupHopf.Points

open TensorProduct

universe u v w

variable {k : Type u} [CommRing k]

/-- **The `A`-points of an affine group form a topological group** for the
coordinate-evaluation topology, whenever `A` is a commutative topological ring
([Va3, §2.1] for the ambient finite-adelic groups used here). -/
theorem isTopologicalGroup_evaluationTopology (G : AffineGroupHopf.{u, v} k) (A : Type w)
    [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalRing A] :
    @IsTopologicalGroup (G.Points A) (evaluationTopology G A) _ := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  haveI : ContinuousMul (G.Points A) := by
    constructor
    rw [continuous_induced_rng]
    refine continuous_pi fun x => ?_
    show Continuous fun fg : G.Points A × G.Points A => (fg.1 * fg.2) x
    have key : ∀ t : G.Coord ⊗[k] G.Coord,
        Continuous fun fg : G.Points A × G.Points A =>
          (LinearMap.mul' k A) (TensorProduct.map (coordLinearMap fg.1)
            (coordLinearMap fg.2) t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simpa using! continuous_const
      | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, coordLinearMap_apply]
          exact ((evaluation_continuous G A a).comp continuous_fst).mul
            ((evaluation_continuous G A b).comp continuous_snd)
      | add s t hs ht => simpa using! hs.add ht
    simpa using! key (Coalgebra.comul (R := k) x)
  haveI : ContinuousInv (G.Points A) := by
    constructor
    rw [continuous_induced_rng]
    refine continuous_pi fun x => ?_
    show Continuous fun f : G.Points A => f (HopfAlgebra.antipode k x)
    exact evaluation_continuous G A _
  exact ⟨⟩

/-- **The `A`-points of an affine group are totally disconnected** as soon as
the coefficient ring `A` is ([Va3, §2.1]).  The evaluation topology is induced
by the injective map sending a point to its tuple of coordinate values, and a
product of totally disconnected spaces is totally disconnected, as is any
subspace of one.

This reduces the total-disconnectedness clause of [Va3, §2.1] for the ambient
finite-adelic groups to the same property of the finite adele ring itself. -/
theorem totallyDisconnectedSpace_evaluationTopology (G : AffineGroupHopf.{u, v} k) (A : Type w)
    [CommRing A] [Algebra k A] [TopologicalSpace A] [TotallyDisconnectedSpace A] :
    @TotallyDisconnectedSpace (G.Points A) (evaluationTopology G A) := by
  letI : TopologicalSpace (G.Points A) := evaluationTopology G A
  have hinj : Function.Injective fun (f : G.Points A) => (fun x : G.Coord => f x) :=
    fun _ _ h => ext fun x => congrFun h x
  exact ((Topology.IsEmbedding.induced hinj).isTotallyDisconnected_range).1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end AffineGroupHopf.Points

end VasiuICM
