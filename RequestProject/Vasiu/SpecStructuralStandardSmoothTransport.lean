import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.RingTheory.RingHom.StandardSmooth

/-! Exact ΓSpec transport of standard-smooth and standard-relative-dimension
properties for the original structural scalar map of Spec.map φ. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B)

theorem specStructuralSections_standardSmooth_iff :
    letI := (Spec.map (CommRingCat.ofHom φ)).sectionsAlgebra ⊤
    Algebra.IsStandardSmooth R Γ(Spec (.of B),⊤) ↔ φ.IsStandardSmooth := by
  letI := (Spec.map (CommRingCat.ofHom φ)).sectionsAlgebra ⊤
  rw [← RingHom.isStandardSmooth_algebraMap]
  change (((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (by simp)).hom).IsStandardSmooth ↔ _
  have he : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (by simp) =
    (Spec.map (CommRingCat.ofHom φ)).appTop := Scheme.Hom.appLE_eq_app _
  rw [he, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp,
    RingHom.isStandardSmooth_respectsIso.cancel_right_isIso]
  rfl

theorem specStructuralSections_relativeDimension_iff (d : ℕ) :
    letI := (Spec.map (CommRingCat.ofHom φ)).sectionsAlgebra ⊤
    Algebra.IsStandardSmoothOfRelativeDimension d R Γ(Spec (.of B),⊤) ↔
       RingHom.IsStandardSmoothOfRelativeDimension d φ := by
  letI := (Spec.map (CommRingCat.ofHom φ)).sectionsAlgebra ⊤
  rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap d]
  change RingHom.IsStandardSmoothOfRelativeDimension d
    (((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (by simp)).hom) ↔ _
  have he : (Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ (by simp) =
    (Spec.map (CommRingCat.ofHom φ)).appTop := Scheme.Hom.appLE_eq_app _
  rw [he, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.hom_comp,
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := d)).cancel_right_isIso]
  rfl

#print axioms specStructuralSections_standardSmooth_iff
#print axioms specStructuralSections_relativeDimension_iff
end VasiuICM
