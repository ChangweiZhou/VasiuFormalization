import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! A nonzero nonunit parameter over a field is transcendental, including
in its actual injective function-field image. No residue separability is used. -/
namespace VasiuICM.RationalExtension

theorem transcendental_of_nonzero_nonunit
    (K R : Type*) [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    (t : R) (ht : t ≠ 0) (hnu : ¬ IsUnit t) : Transcendental K t := by
  intro h
  exact hnu (h.isIntegral.isUnit ht)

theorem transcendental_image_of_nonzero_nonunit
    (K R F : Type*) [Field K] [CommRing R] [IsDomain R] [CommRing F]
    [Algebra K R] [Algebra K F] (j : R →ₐ[K] F) (hj : Function.Injective j)
    (t : R) (ht : t ≠ 0) (hnu : ¬ IsUnit t) : Transcendental K (j t) := by
  intro h
  exact transcendental_of_nonzero_nonunit K R t ht hnu
    ((isAlgebraic_algHom_iff j hj).mp h)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.transcendental_of_nonzero_nonunit

#print axioms VasiuICM.RationalExtension.transcendental_image_of_nonzero_nonunit
