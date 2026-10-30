import RequestProject.Vasiu.AffineStructuralSectionsFinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Source smoothness on the literal structural global-section algebra. This
supplies the actual source-algebra input to a future invariant descent proof,
not smoothness of the quotient algebra. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}}

theorem structural_affine_globalSections_smooth
    (p : X ⟶ Spec (.of R)) [Smooth p] [IsAffine X] :
    letI := p.sectionsAlgebra ⊤
    Algebra.Smooth R Γ(X,⊤) := by
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ ⊤ (by simp)).hom).Smooth
  exact (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)).comp
    (p.smooth_appLE (isAffineOpen_top (Spec (.of R))) (isAffineOpen_top X) (by simp))

end VasiuICM
#print axioms VasiuICM.structural_affine_globalSections_smooth
