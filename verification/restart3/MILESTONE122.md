# M122 — Actual reduced-target structural-unit coefficient H0

For any affine base change g:T→S with reduced locally noetherian T, the literal original structural-unit Čech complex has exact coefficient H0 over Γ(T,top). No flatness of g or of this coefficient algebra is assumed.

The actual affine tensor charts produce the C0/C1 comparison square. Actual reduced-target structural constants, native global-section kernel gluing, and the native pullback-unit isomorphism produce the target kernel equivalence with Γ(T,top). A proved pure-tensor unit readback identifies the literal augmentation. Explicit tensor-factor commutation and restriction of scalars then apply the checked generic comparison lemma.

Separately, AffineCoefficientSpecMap constructs Spec D→S from φ:Γ(S,top)→D, proves its exact appLE scalar equation, and produces the literal R-linear ΓSpec coefficient equivalence. This removes the risk of treating quotient rings and their Spec section rings as definitionally equal in the upcoming prime-quotient application.

Four immutable candidates passed fixed Lean 4.28.0 checks: AugmentedCechComparisonV2, AffineCoefficientSpecMapV2, StructuralUnitReducedTargetCechV1, StructuralUnitReducedTargetExactV1. All printed axioms are among propext, Classical.choice, Quot.sound. Sources exactly match successful candidate bytes.

This is the actual geometric input for prime dévissage, not yet the completed original nonreduced-base constants theorem. Actual flatness of the two original Čech terms, prime quotient specialization, and the final augmentation-to-global-functions identification are still to be joined. Finite local freeness and arbitrary nonflat positive-divisor H0 base change remain open. Publication is pending approval; no remote commit is claimed.
