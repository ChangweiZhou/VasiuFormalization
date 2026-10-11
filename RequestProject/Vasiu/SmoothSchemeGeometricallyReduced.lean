import RequestProject.Vasiu.SmoothSchemeReduced
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! # Geometric reducedness of smooth schemes

Every actual field pullback of a smooth morphism is smooth over an integral
base, so the existing reducedness producer applies. This yields geometric
reducedness. Together with flatness, it also gives reducedness over every
reduced locally noetherian base.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

/-- Smoothness implies geometric reducedness, by testing the actual
pullbacks along field-valued points of the base. -/
theorem smoothScheme_geometricallyReduced
    {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f] : GeometricallyReduced f := by
  letI : ObjectProperty.IsClosedUnderIsomorphisms
      (C := Scheme.{u}) AlgebraicGeometry.IsReduced :=
    ⟨fun {U V} e hU => by
      letI : AlgebraicGeometry.IsReduced U := hU
      exact AlgebraicGeometry.isReduced_of_isOpenImmersion e.inv⟩
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := AlgebraicGeometry.IsReduced)).mpr
  intro K _ y
  exact smoothScheme_isReduced_of_integral_base (pullback.snd f y)

/-- A smooth scheme over a reduced locally noetherian base is reduced. -/
theorem smoothScheme_isReduced_of_reduced_locallyNoetherian_base
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsReduced Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Smooth f] : AlgebraicGeometry.IsReduced X := by
  letI : GeometricallyReduced f := smoothScheme_geometricallyReduced f
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian f

end VasiuICM

#print axioms VasiuICM.smoothScheme_geometricallyReduced
#print axioms VasiuICM.smoothScheme_isReduced_of_reduced_locallyNoetherian_base
