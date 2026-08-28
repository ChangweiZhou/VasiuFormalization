import RequestProject.Conditional.GoodHodgeCoverFiniteProduct

/-!
# Public classical-adjoint good Hodge cover endpoint

This module exposes the finite-factor form of Vasiu Claim 5.9.5.  Its scope is
the formalized nonempty finite-product classical adjoint package: every leaf is
a simple classical source representation, and every internal node carries the
actual product datum and the exact standard quasi-product interfaces.
-/

namespace VasiuICM

universe u

/-- **Public form of Vasiu Claim 5.9.5 for a factorized classical adjoint
datum.**  The final cover is constructed by iterating the simple Dynkin
construction and binary Hodge quasi-product.  The assumptions are the per-leaf
Deligne/PEL/reflex/integral/central-extension interfaces carried by the
factorization itself and the fixed-semantic quasi-product interfaces; the
theorem does not assume a cover of the full datum. -/
noncomputable def goodHodgeCover_classicalAdjoint
    (T : HodgeCoverTheory.{u})
    {A : AdjointAbelianShimuraDatumAtPrime T}
    (F : ClassicalAdjointFactorization T A)
    (P : IteratedHodgeQuasiProductTheoremInterfaces T) :
    GoodHodgeCoverData T A :=
  goodHodgeCover_finiteProduct T F P

end VasiuICM

#print axioms VasiuICM.goodHodgeCover_classicalAdjoint
