import RequestProject.Vasiu.StandardModularVa3FullHeckeStabilizer
import RequestProject.Concrete.AffineGroupPointsTopologicalGroup
import RequestProject.Foundations.FiniteAdeleTotallyDisconnected

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# [Va3, §2.1] for the two ambient finite-adelic groups of the modular index

Informal source reference: `Va3_src/Va3_2003.tex`, §2.1 — the ambient group of
a Shimura pair is a topological group (indeed locally compact and totally
disconnected).

The topological-group half of that clause is a **theorem** at the modular
production index, for both ambient groups used there:

* `toricIdeleGroup_isTopologicalGroup` — the toric idele group `𝔾ₘ(𝔸_f)`;
* `fullAmbientGroup_isTopologicalGroup` — the full ambient group
  `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`.

The total-disconnectedness half is a theorem as well
(`toricIdeleGroup_totallyDisconnected`,
`fullAmbientGroup_totallyDisconnected`): the point groups embed in a product of
copies of the finite adele ring, which is totally disconnected
(`VasiuICM.totallyDisconnectedSpace_finiteAdeleRing`).  Only local compactness
remains an input.

Both are instances of the general statement
`AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology`: the points of
an affine group over a commutative topological ring form a topological group
for the coordinate-evaluation topology, and the finite adele ring of `ℚ` is a
topological ring.
-/

namespace VasiuICM

namespace StandardModularAdelicTopologicalGroup

open StandardModularVa3ComponentAction StandardModularVa3FullHecke

/-- **[Va3, §2.1] for the toric idele group `𝔾ₘ(𝔸_f)`**: it is a topological
group for the coordinate-evaluation topology. -/
theorem toricIdeleGroup_isTopologicalGroup :
    @IsTopologicalGroup ToricIdeleGroup multiplicativeFiniteAdelePointTopology _ :=
  AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology
    MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing

/-- **[Va3, §2.1] for the full ambient group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`**: it
is a topological group for the coordinate-evaluation topology. -/
theorem fullAmbientGroup_isTopologicalGroup :
    @IsTopologicalGroup FullAmbientGroup toricTargetFiniteAdelePointTopology _ :=
  AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology
    ModularCurveToricTarget.group RationalFiniteAdeleRing

/-- The finite adele ring of `ℚ` is totally disconnected. -/
theorem rationalFiniteAdeleRing_totallyDisconnected :
    TotallyDisconnectedSpace RationalFiniteAdeleRing :=
  totallyDisconnectedSpace_finiteAdeleRing ℤ ℚ

/-- **[Va3, §2.1] for the toric idele group `𝔾ₘ(𝔸_f)`, total-disconnectedness
half.** -/
theorem toricIdeleGroup_totallyDisconnected :
    @TotallyDisconnectedSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology := by
  haveI := rationalFiniteAdeleRing_totallyDisconnected
  exact AffineGroupHopf.Points.totallyDisconnectedSpace_evaluationTopology
    MultiplicativeFiniteAdeleGroup RationalFiniteAdeleRing

/-- **[Va3, §2.1] for the full ambient group `G₂(𝔸_f)`, total-disconnectedness
half.** -/
theorem fullAmbientGroup_totallyDisconnected :
    @TotallyDisconnectedSpace FullAmbientGroup toricTargetFiniteAdelePointTopology := by
  haveI := rationalFiniteAdeleRing_totallyDisconnected
  exact AffineGroupHopf.Points.totallyDisconnectedSpace_evaluationTopology
    ModularCurveToricTarget.group RationalFiniteAdeleRing

end StandardModularAdelicTopologicalGroup

end VasiuICM
