import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Span

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] [IsDomain A] (E : A) (hE : E ≠ 0)

def principalIdealCoordinateEquiv : A ≃ₗ[A] (Ideal.span {E}) :=
  LinearEquiv.toSpanNonzeroSingleton A A E hE

theorem principalIdealCoordinateEquiv_apply (a : A) :
    (principalIdealCoordinateEquiv A E hE a : A) = a * E := rfl

theorem principalIdealCoordinateEquiv_symm_mul (z : Ideal.span {E}) :
    (principalIdealCoordinateEquiv A E hE).symm z * E = (z : A) := by
  exact congrArg Subtype.val ((principalIdealCoordinateEquiv A E hE).apply_symm_apply z)

def principalIdealGenerator : Ideal.span {E} := ⟨E, Ideal.subset_span (Set.mem_singleton _)⟩

theorem principalIdealCoordinateEquiv_one :
    principalIdealCoordinateEquiv A E hE 1 = principalIdealGenerator A E := by
  apply Subtype.ext
  change 1 * E = E
  exact one_mul E

end VasiuICM
