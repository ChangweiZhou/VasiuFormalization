import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Smoothness of the original affine section algebras with their literal
existing structural scalar action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem affineAtlas_sections_smooth (U : A.carrier.affineOpens) :
    letI := A.hom.sectionsAlgebra U.1
    Algebra.Smooth R Γ(A.carrier,U.1) := by
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ A.hom.appLE ⊤ U.1 (by simp)).hom).Smooth
  exact (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp
    (A.hom.smooth_appLE (isAffineOpen_top (Spec (.of R))) U.2 (by simp))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_sections_smooth
