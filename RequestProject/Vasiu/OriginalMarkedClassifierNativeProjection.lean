import RequestProject.Vasiu.OriginalMarkedClassifierNativeCoefficientMap
import RequestProject.Vasiu.OriginalMarkedClassifierNativeSectionConstructor
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Native normalization retains the literal universal coefficient projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open StandardModularUniversalProjectiveCurve WeierstrassCubic
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T)

theorem classifierNativeSection_coefficientMap
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (classifierNativeSection R M U).val ≫ classifierNativeCoefficientMap R M =
      (classifierProjectedSection R M U).val := by
  rw [classifierNativeSection_val,Category.assoc,classifierNativeIso_coefficientMap]
  exact (classifierProjectedSection_val R M U).symm

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeSection_coefficientMap
