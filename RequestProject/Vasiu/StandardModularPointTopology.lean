import RequestProject.Concrete.AdelicLevel
import RequestProject.Vasiu.StandardModularFiniteAdeleLevel

/-!
# Evaluation topology on represented point spaces

The finite-adelic level must live in represented group points such as
`G(A_f)`.  The existing point functor `AffineGroupHopf.Points` is an algebraic
group-valued functor and intentionally carries no topology.  This module adds
the first explicit topology needed on the M1 path: the topology induced by all
coordinate-evaluation maps into the coefficient topological ring.

No global instance is installed.  Downstream declarations choose this topology
explicitly for the fixed standard modular groups, so no unrelated point-space
API is changed.
-/

/-! This compatibility module re-exports the shared point topology from
`RequestProject.Concrete.AdelicLevel`. -/
