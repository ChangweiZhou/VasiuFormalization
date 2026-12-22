import RequestProject.Vasiu.AffineEtaleStandardTargetRelativeDimension
import RequestProject.Vasiu.SpecStructuralStandardSmoothTransport

/-! Standard-smooth affine spectrum target chart reflection, retaining the
original appLE ring map rather than an unrelated section-algebra certificate. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {R B : Type} [CommRing R] [CommRing B] {X : Scheme}

theorem specEtale_standardTarget_relativeDimension (d : ℕ) (φ : R →+* B)
    (q : X ⟶ Spec (.of B)) [IsAffine X] [Etale q]
    [SmoothOfRelativeDimension d (q ≫ Spec.map (CommRingCat.ofHom φ))]
    (x : X) (hstd : φ.IsStandardSmooth) :
    RingHom.IsStandardSmoothOfRelativeDimension d φ := by
  apply (specStructuralSections_relativeDimension_iff φ d).mp
  exact affineEtale_standardTarget_relativeDimension d q (Spec.map (CommRingCat.ofHom φ)) x
    ((specStructuralSections_standardSmooth_iff φ).mpr hstd)

#print axioms specEtale_standardTarget_relativeDimension
end VasiuICM
