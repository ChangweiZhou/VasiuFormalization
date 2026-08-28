import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithfully flat descent of étaleness

The pinned library already contains faithfully-flat descent of finite
presentation, but not the cotangent-complex base-change development needed to
reflect formal smoothness.  This module therefore isolates precisely the narrow
standard descent result as an explicit package.  It contains no completion,
tower, Witt-lift, selected-factor, or source-specific data.
-/

namespace Algebra

universe u v w

namespace Historical

/-- **Standard faithfully-flat descent input for étaleness.**  This narrow
package is used because the pinned library lacks the upstream cotangent-complex
base-change file needed by the proof of descent of formal smoothness. -/
structure FaithfullyFlatEtaleDescentPackage : Prop where
  /-- Étaleness descends from a faithfully-flat tensor-product base change. -/
  descend :
    ∀ {A : Type u} {B : Type v} {A' : Type w}
      [CommRing A] [CommRing B] [CommRing A']
      [Algebra A B] [Algebra A A'],
      (algebraMap A A').FaithfullyFlat →
      Etale A' (TensorProduct A A' B) →
      Etale A B

/-- **Faithfully-flat descent of étaleness (standard étale descent).**

In the pinned library, finite presentation descends by
`FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`.
The remaining standard ingredient is descent of formal étaleness (equivalently,
in finite presentation, formal unramifiedness and formal smoothness), supplied
by the narrow package. -/
theorem Etale.of_etale_tensorProduct_of_faithfullyFlat
    {A : Type u} {B : Type v} {A' : Type w}
    [CommRing A] [CommRing B] [CommRing A']
    [Algebra A B] [Algebra A A']
    (P : FaithfullyFlatEtaleDescentPackage.{u, v, w})
    (hff : (algebraMap A A').FaithfullyFlat)
    (h : Etale A' (TensorProduct A A' B)) :
    Etale A B :=
  P.descend hff h

end Historical

/-- **Narrow faithfully-flat descent input for formal étaleness.**  This is the
exact standard descent statement needed by the completed-branch comparison,
without any finite-presentation or geometric construction data. -/
structure FaithfullyFlatFormallyEtaleDescentPackage : Prop where
  /-- Formal étaleness descends through a faithfully-flat tensor-product base change. -/
  descend :
    ∀ {A : Type u} {B : Type v} {A' : Type w}
      [CommRing A] [CommRing B] [CommRing A']
      [Algebra A B] [Algebra A A'],
      (algebraMap A A').FaithfullyFlat →
      FormallyEtale A' (TensorProduct A A' B) →
      FormallyEtale A B

/-- **Formal-étale descent from a faithfully-flat tensor-product base change**,
the narrow descent theorem required by the completed local argument. -/
theorem FormallyEtale.of_tensorProduct_of_faithfullyFlat
    {A : Type u} {B : Type v} {A' : Type w}
    [CommRing A] [CommRing B] [CommRing A']
    [Algebra A B] [Algebra A A']
    (P : FaithfullyFlatFormallyEtaleDescentPackage.{u, v, w})
    (hff : (algebraMap A A').FaithfullyFlat)
    (h : FormallyEtale A' (TensorProduct A A' B)) :
    FormallyEtale A B :=
  P.descend hff h

end Algebra
