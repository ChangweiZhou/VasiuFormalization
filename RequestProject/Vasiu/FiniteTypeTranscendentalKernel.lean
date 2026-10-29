import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Algebraic.Integral

/-! A transcendental coordinate prevents a finite-type field-valued point
from having maximal kernel. -/
namespace VasiuICM
variable {K A L : Type*} [Field K] [CommRing A] [Field L]
  [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]

theorem not_isMaximal_ker_of_transcendental
    (f : A →ₐ[K] L) (x : A) (hx : Transcendental K (f x)) :
    ¬ (RingHom.ker f.toRingHom).IsMaximal := by
  intro hm
  let I := RingHom.ker f.toRingHom
  letI : I.IsMaximal := hm
  letI := Ideal.Quotient.field I
  letI : Module.Finite K (A ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let q : A ⧸ I →ₐ[K] L := Ideal.Quotient.liftₐ I f (fun a ha => ha)
  have h : IsAlgebraic K (Ideal.Quotient.mk I x) :=
    (IsIntegral.of_finite K (Ideal.Quotient.mk I x)).isAlgebraic
  exact hx (h.algHom q)

#print axioms not_isMaximal_ker_of_transcendental
end VasiuICM
