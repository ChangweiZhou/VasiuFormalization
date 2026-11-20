import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Vasiu.GL2AdjointSplitReductive

/-!
# Reductivity of the represented modular adjoint group

The represented group `GL2Adjoint.pgl2` is the scheme-theoretic image of the
actual conjugation representation of `GL₂` on `sl₂`.  The only external input
below is the exact classical central-quotient theorem used by the source:
SGA 3, Expose XXII, Corollaire 4.3.2.  It is specialized to the already
constructed groups, centre, and quotient morphism; it contains no Shimura
datum, canonical model, integral model, or transfer conclusion.
-/

namespace VasiuICM
namespace GL2Adjoint

/-- SGA 3, Expose XXII, Corollaire 4.3.2, specialized to the actual
represented central quotient `GL₂ -> PGL₂`: the central quotient of the
reductive source is reductive.  Both sides are stated with the weak
(root-generation) predicate `IsReductive`, not SGA 3 reductivity. -/
structure SGA3AdjointQuotientReductivity : Prop where
  of_centralQuotient :
    AffineGroupHopf.IsReductive gl2 ->
    AffineGroupHopf.Hom.IsCentralQuotient centre adjointQuotient ->
    AffineGroupHopf.IsReductive pgl2

/-- The represented rational `PGL₂` satisfies the retained quotient theorem
interface by its explicit split torus, opposite roots, and generation proof.
No caller-supplied SGA 3 reductivity assumption remains on the modular path. -/
noncomputable def standardAdjointQuotientReductivity :
    SGA3AdjointQuotientReductivity where
  of_centralQuotient := fun _ _ =>
    GL2AdjointSplitReductive.isReductive

/-- The explicit split-root proof of weak (root-generation) reductivity
(`IsReductive`) for the represented rational adjoint group. -/
theorem pgl2_isReductive_explicit :
    AffineGroupHopf.IsReductive pgl2 :=
  GL2AdjointSplitReductive.isReductive

/-- The actual represented `PGL₂` is weakly (root-generation) reductive
(`IsReductive`, not SGA 3 reductivity).  This consumes the narrow
SGA 3 source theorem only after the concrete `GL₂` reductivity proof and the
constructed central quotient have been supplied. -/
theorem pgl2_isReductive
    (fppf : StandardAdjointQuotientFppfTheorem)
    (sga3 : SGA3AdjointQuotientReductivity) :
    AffineGroupHopf.IsReductive pgl2 :=
  sga3.of_centralQuotient GL2SplitReductive.isReductive
    (adjointCentralQuotient fppf)

end GL2Adjoint
end VasiuICM
