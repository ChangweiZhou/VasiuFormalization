import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Invariant.Defs

/-!
# Embedded invariant rings and fixed subalgebras

This file supplies the canonical equivalence associated to an injectively
embedded invariant ring.
-/

namespace VasiuICM.Verified

noncomputable section

/-- **Invariant-subalgebra equivalence.** If every fixed element of `B` comes
from `A` and the algebra map is injective, then `A` is canonically equivalent
to the fixed-point subalgebra. -/
noncomputable def fixedSubalgebraEquiv_of_isInvariant_of_injective
    {C A B G : Type*}
    [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra A B] [Algebra C B]
    [IsScalarTower C A B]
    [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[A] B))
    (hInv :
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      Algebra.IsInvariant A B G)
    (hInjective : Function.Injective (algebraMap A B)) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
    letI : SMulCommClass G C B := SMul.comp.smulCommClass ⇑ρ
    A ≃ₐ[C] FixedPoints.subalgebra C B G := by
  letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
  letI : SMulCommClass G C B := SMul.comp.smulCommClass ⇑ρ
  let f : A →ₐ[C] FixedPoints.subalgebra C B G :=
    AlgHom.codRestrict ((IsScalarTower.toAlgHom C A B))
      (FixedPoints.subalgebra C B G) (by
        intro a g
        exact (ρ g).commutes a)
  apply AlgEquiv.ofBijective f
  constructor
  · intro a b hab
    apply hInjective
    exact congrArg Subtype.val hab
  · intro b
    rcases hInv.isInvariant b.1 b.2 with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩

/-- The canonical invariant-subalgebra equivalence is the algebra map on
underlying elements. -/
@[simp] theorem fixedSubalgebraEquiv_of_isInvariant_of_injective_apply
    {C A B G : Type*}
    [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra A B] [Algebra C B]
    [IsScalarTower C A B]
    [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[A] B))
    (hInv :
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      Algebra.IsInvariant A B G)
    (hInjective : Function.Injective (algebraMap A B)) (a : A) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
    letI : SMulCommClass G C B := SMul.comp.smulCommClass ⇑ρ
    ((fixedSubalgebraEquiv_of_isInvariant_of_injective ρ hInv hInjective a :
      FixedPoints.subalgebra C B G) : B) = algebraMap A B a := by
  rfl

/-- The inverse of the canonical equivalence sends the image of `a` back to
`a`. -/
@[simp] theorem fixedSubalgebraEquiv_of_isInvariant_of_injective_symm_apply
    {C A B G : Type*}
    [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra A B] [Algebra C B]
    [IsScalarTower C A B]
    [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[A] B))
    (hInv :
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      Algebra.IsInvariant A B G)
    (hInjective : Function.Injective (algebraMap A B)) (a : A) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
    letI : SMulCommClass G C B := SMul.comp.smulCommClass ⇑ρ
    (fixedSubalgebraEquiv_of_isInvariant_of_injective (C := C) ρ hInv hInjective).symm
      (fixedSubalgebraEquiv_of_isInvariant_of_injective (C := C) ρ hInv hInjective a) = a := by
  simp

end

end VasiuICM.Verified
