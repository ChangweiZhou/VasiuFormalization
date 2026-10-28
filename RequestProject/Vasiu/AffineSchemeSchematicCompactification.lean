import RequestProject.Vasiu.FiniteTypeAffineSchematicCompactification
import RequestProject.Vasiu.AffineStructuralSectionMap
import RequestProject.Vasiu.AffineStructuralSectionsFinitePresentation

/-! ONE actual affine scheme over a noetherian base, with the literal
structural section algebra and its actual isoSpec map retained. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [IsAffine X]

theorem affineScheme_exists_schematic_compactification (f : X ⟶ Spec (.of R))
    [LocallyOfFinitePresentation f] :
    ∃ (Xbar : Scheme.{u}) (j : X ⟶ Xbar) (p : Xbar ⟶ Spec (.of R)),
      IsOpenImmersion j ∧ IsProper p ∧ LocallyOfFinitePresentation p ∧ j ≫ p = f := by
  letI := f.sectionsAlgebra ⊤
  letI : Algebra.FinitePresentation R Γ(X,⊤) :=
    structural_affine_globalSections_finitePresentation f
  obtain ⟨Xbar,j,p,hj,hp,hfp,hfac⟩ :=
    finiteType_affine_exists_schematic_compactification R Γ(X,⊤)
  letI : IsOpenImmersion j := hj
  refine ⟨Xbar,X.isoSpec.hom ≫ j,p,inferInstance,hp,hfp,?_⟩
  rw [Category.assoc,hfac]
  exact affineStructural_spec_map f

end VasiuICM
#print axioms VasiuICM.affineScheme_exists_schematic_compactification
