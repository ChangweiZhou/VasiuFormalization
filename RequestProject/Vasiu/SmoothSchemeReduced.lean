import RequestProject.Vasiu.StandardSmoothReduced
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Smooth schemes over integral bases are reduced

On the standard-smooth affine neighborhoods supplied by the actual smooth
morphism, the nonempty affine base ring is a domain. The checked algebraic
reducedness theorem applies to the source ring. Localization then gives
reduced stalks, and the sheaf criterion gives reducedness of the whole
original scheme. No integrality of the source is assumed.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

/-- Reducedness is a consequence of smoothness over an integral base. -/
theorem smoothScheme_isReduced_of_integral_base
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  letI (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
    letI : Nonempty U := ⟨⟨f x, e hx⟩⟩
    letI : _root_.IsReduced Γ(X, V) :=
      standardSmooth_isReduced_of_isDomain (f.appLE U V e).hom hs
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : V)
    letI : IsLocalization.AtPrime (X.presheaf.stalk x)
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hV.isLocalization_stalk ⟨x, hx⟩
    exact isReduced_localizationPreserves
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) inferInstance
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

end VasiuICM

#print axioms VasiuICM.smoothScheme_isReduced_of_integral_base
