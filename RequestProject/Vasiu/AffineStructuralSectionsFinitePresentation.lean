import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Finite presentation of the actual structural section algebra over the
literal base ring, with the ΓSpec transport retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X : Scheme.{u}}

theorem structural_affine_sections_finitePresentation
    (p : X ⟶ Spec (.of D)) [LocallyOfFinitePresentation p]
    (U : X.Opens) (hU : IsAffineOpen U) :
    letI := p.sectionsAlgebra U
    Algebra.FinitePresentation D Γ(X,U) := by
  letI := p.sectionsAlgebra U
  change (((Scheme.ΓSpecIso (.of D)).inv ≫ p.appLE ⊤ U (by simp)).hom).FinitePresentation
  exact (p.finitePresentation_appLE (isAffineOpen_top (Spec (.of D))) hU (by simp)).comp
    (RingHom.FinitePresentation.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of D)).inv))

theorem structural_affine_globalSections_finitePresentation
    (p : X ⟶ Spec (.of D)) [LocallyOfFinitePresentation p] [IsAffine X] :
    letI := p.sectionsAlgebra ⊤
    Algebra.FinitePresentation D Γ(X,⊤) :=
  structural_affine_sections_finitePresentation p ⊤ (isAffineOpen_top X)

end VasiuICM
#print axioms VasiuICM.structural_affine_sections_finitePresentation
#print axioms VasiuICM.structural_affine_globalSections_finitePresentation
