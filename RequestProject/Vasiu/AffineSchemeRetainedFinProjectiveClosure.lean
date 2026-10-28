import RequestProject.Vasiu.FiniteCoordinatePolynomialChartSchematicClosure
import RequestProject.Vasiu.AffineStructuralSectionMap
import RequestProject.Vasiu.AffineStructuralSectionsFinitePresentation
import Mathlib.RingTheory.FiniteType

/-! Small coordinate labels are chosen in the original finite-type
presentation, before projectivization. The actual projective closure and
closed embedding retain that choice; no Proj reindex identification occurs. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} [IsAffine X]

theorem affineScheme_exists_retained_fin_projective_closure
    (p : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation p] :
    ∃ (n : ℕ) (i : X ⟶ Spec (.of (MvPolynomial (Fin n) R)))
      (Z : Scheme.{u}) (j : X ⟶ Z)
      (c : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin n)) R))
      (q : Z ⟶ Spec (.of R)),
      IsClosedImmersion i ∧ IsOpenImmersion j ∧ IsClosedImmersion c ∧
      IsProper q ∧ LocallyOfFinitePresentation q ∧
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) = p ∧
      j ≫ q = p ∧
      q = c ≫ polynomialProjectiveSpaceToSpec (Option (Fin n)) R ∧
      j ≫ c = i ≫ optionChartSpecι (Fin n) R := by
  letI := p.sectionsAlgebra ⊤
  letI : Algebra.FinitePresentation R Γ(X,⊤) :=
    structural_affine_globalSections_finitePresentation p
  obtain ⟨n,φ,hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R Γ(X,⊤))
  let i : X ⟶ Spec (.of (MvPolynomial (Fin n) R)) :=
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ.toRingHom) hφ
  letI : IsClosedImmersion i := by
    change IsClosedImmersion (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    infer_instance
  have hstructure : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R Γ(X,⊤))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact φ.comp_algebraMap
  have hi : i ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R))) = p := by
    dsimp only [i]
    rw [Category.assoc,hstructure]
    exact affineStructural_spec_map p
  refine ⟨n,i,polynomialChartSchematicClosure i,polynomialChartToSchematicClosure i,
    (i ≫ optionChartSpecι (Fin n) R).imageι,polynomialChartSchematicClosureStructure i,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hi,?_,rfl,?_⟩
  · exact (polynomialChartToSchematicClosure_structure i).trans hi
  · exact Scheme.Hom.toImage_imageι _

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.affineScheme_exists_retained_fin_projective_closure
