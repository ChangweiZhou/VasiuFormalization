import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The literal structural section algebra of ANY affine source chart is
locally standard smooth of the given relative dimension over the SAME base
ring. This is the native appLE property, not an independently chosen algebra. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem structural_affine_sections_locally_standardSmooth_relativeDimension
    (d : ℕ) (p : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension d p]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := p.sectionsAlgebra U
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap R Γ(X,U)) := by
  letI := p.sectionsAlgebra U
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
    (((Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ U (by simp)).hom)
  rw [CommRingCat.hom_comp,
    (RingHom.locally_respectsIso
      (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d))).cancel_left_isIso]
  exact HasRingHomProperty.appLE (@SmoothOfRelativeDimension d) p inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)

#print axioms structural_affine_sections_locally_standardSmooth_relativeDimension
end VasiuICM
