import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Etale.Basic

/-!
# Finite étale invariant algebras

This module isolates the standard finite-étale quotient theorem used in the
finite-group tower argument.  It concerns one finite étale algebra with one
finite group action and says only that, when the group order is invertible, the
fixed subalgebra is étale.  It contains no data specific to the application.
-/

namespace VasiuICM.Conditional

/-- **External standard finite-étale quotient theory.**

For a finite étale algebra acted on by a finite group whose order is invertible
in the base, the fixed subalgebra is étale over the base.  This is the sole
permitted atomic external interface for tame invariants. -/
structure TameFiniteEtaleInvariantPackage.{uA, uB, uG} : Prop where
  /-- The fixed algebra of a tame finite action on a finite étale algebra is
  étale. -/
  fixed_etale :
    ∀ {A : Type uA} {B : Type uB} {G : Type uG}
      [CommRing A] [CommRing B] [Algebra A B]
      [Group G] [Fintype G]
      (ρ : G →* (B ≃ₐ[A] B))
      (hfinite : Module.Finite A B)
      (hetale : Algebra.Etale A B)
      (hcard : IsUnit (Fintype.card G : A)),
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑ρ
      Algebra.Etale A (FixedPoints.subalgebra A B G)

end VasiuICM.Conditional
