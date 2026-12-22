import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Affine intersections over an affine separated base, for the actual chart cover. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM

theorem isAffineOpen_inf_over_affine {X S : Scheme.{u}}
    (f : X ⟶ S) [IsAffine S] [IsSeparated f]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) := by
  letI : IsAffine U := hU
  letI : IsAffineHom (U.ι ≫ f) := inferInstance
  letI : IsAffineHom U.ι := IsAffineHom.of_comp U.ι f
  have h := (hV.preimage U.ι).image_of_isOpenImmersion U.ι
  simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι] using h

#print axioms isAffineOpen_inf_over_affine
end VasiuICM
