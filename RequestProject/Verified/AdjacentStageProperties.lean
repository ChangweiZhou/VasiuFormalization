import RequestProject.Verified.AdjacentQuotientAction
import Mathlib

/-!
# Ring-theoretic properties of the adjacent stage extension
(protocol Phase II §11–§12; addendum §9)

Downstream consumers of the adjacent fixed-ring identity `adjacent_isInvariant`
(`RequestProject/Verified/AdjacentQuotientAction.lean`).  For a finite `2`-group
`G` acting on a commutative ring `B` with its verified index-two subnormal series,
these record the algebraic properties of each adjacent stage extension
`A_i = B^{H_i} ⊆ A_{i+1} = B^{H_{i+1}}` needed for the going-up argument
(`Va2_2003.tex` §6.8 / `GST_src/ST.tex` §8.2).

Main declarations:

* `TwoGroupTower.stage_isDomain` (protocol §12) — when `B` is an integral domain,
  every stage ring `A_i` is an integral domain (it is a subring of `B`).
* `TwoGroupTower.adjacent_isIntegral` (protocol §11) — the adjacent extension
  `A_i → A_{i+1}` is integral.  Proved from the order-two quotient action:
  `A_{i+1}` is `Q_i`-invariant over `A_i` (`adjacent_isInvariant`) with `Q_i`
  finite, so Mathlib's `Algebra.IsInvariant.isIntegral` applies.  (This is the
  finite-group orbit-polynomial integrality of protocol §11, packaged by
  Mathlib.)
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **Each stage ring is a domain** (protocol §12).

When `B` is an integral domain, the stage ring `A_i = B^{H_i}`, being a subring of
`B`, is again an integral domain. -/
instance stage_isDomain (T : TwoGroupTower B G) [IsDomain B] (i : ℕ) :
    IsDomain (StageRing T i) := inferInstance

/-- **The adjacent extension is integral** (protocol §11).

For the algebra structure on `A_{i+1}` over `A_i` given by the adjacent inclusion
`adjacentHom`, the extension `A_i → A_{i+1}` is integral.  The proof uses the
order-two quotient action: `A_{i+1}` is the ring of `A_i` over which the finite
group `Q_i = H_i / H_{i+1}` is invariant (`adjacent_isInvariant`), and Mathlib's
`Algebra.IsInvariant.isIntegral` supplies integrality (its underlying content is
exactly the finite-group orbit polynomial `∏_{q ∈ Q_i} (X - q x)`). -/
theorem adjacent_isIntegral (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    Algebra.IsIntegral (StageRing T i) (StageRing T (i+1)) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  haveI : Algebra.IsInvariant (StageRing T i) (StageRing T (i+1)) (AdjacentQuotient T i hi) :=
    adjacent_isInvariant T hi
  exact Algebra.IsInvariant.isIntegral _ _ (AdjacentQuotient T i hi)

end TwoGroupTower

end VasiuICM.Verified
