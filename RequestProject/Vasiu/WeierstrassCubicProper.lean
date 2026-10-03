import RequestProject.Vasiu.StandardModularUniversalProjectiveCurve
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-! # Properness of the actual projective Weierstrass cubic

The homogeneous coordinate ring is of finite type over its degree-zero ring,
using the proved identification with the original coefficient ring. The
existing properness theorem for Proj therefore applies to the constructed
structure morphism. No discriminant or Noetherian hypothesis is required.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The degree-zero identification preserves the actual coefficient map. -/
theorem degreeZero_coefficientMap :
    (algebraMap (degree W 0) (CoordinateRing W)).comp
      (degreeZeroEquiv W).toRingHom = algebraMap A (CoordinateRing W) := by
  ext a
  rfl

/-- The original polynomial quotient is finite type over its actual degree-zero ring. -/
instance finiteType_over_degreeZero :
    Algebra.FiniteType (degree W 0) (CoordinateRing W) := by
  rw [← RingHom.finiteType_algebraMap]
  apply RingHom.FiniteType.of_comp_finiteType (f := (degreeZeroEquiv W).toRingHom)
  rw [degreeZero_coefficientMap, RingHom.finiteType_algebraMap]
  infer_instance

/-- The constructed projective Weierstrass cubic is proper over its coefficient ring. -/
theorem structureMorphism_isProper : IsProper (structureMorphism W) := by
  change IsProper (Proj.toSpecZero (degree W) ≫
    (Scheme.Spec.mapIso (degreeZeroEquiv W).toCommRingCatIso.op).hom)
  infer_instance

end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry

/-- Properness of the actual universal cubic over the existing integral moduli base. -/
theorem projectiveCurveToBase_isProper (R : Type) [CommRing R] :
    IsProper (projectiveCurveToBase R) :=
  WeierstrassCubic.structureMorphism_isProper _

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.WeierstrassCubic.structureMorphism_isProper
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.projectiveCurveToBase_isProper
