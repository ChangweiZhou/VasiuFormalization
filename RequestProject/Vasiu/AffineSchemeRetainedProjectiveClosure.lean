import RequestProject.Vasiu.AffineSchemeSchematicCompactification

/-! The same polynomial-chart schematic closure, with its actual closed
projective embedding retained. This strengthens the one-affine-chart
producer; it makes no claim about products or Segre embeddings. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} [IsAffine X]

theorem affineScheme_exists_retained_projective_closure
    (p : X ⟶ Spec (.of R)) [LocallyOfFinitePresentation p] :
    ∃ (σ : Type u) (_ : Fintype σ)
      (i : X ⟶ Spec (.of (MvPolynomial σ R)))
      (Z : Scheme.{u}) (j : X ⟶ Z)
      (c : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option σ) R))
      (q : Z ⟶ Spec (.of R)),
      IsClosedImmersion i ∧ IsOpenImmersion j ∧ IsClosedImmersion c ∧
      IsProper q ∧ LocallyOfFinitePresentation q ∧
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) = p ∧
      j ≫ q = p ∧
      q = c ≫ polynomialProjectiveSpaceToSpec (Option σ) R ∧
      j ≫ c = i ≫ optionChartSpecι σ R := by
  letI := p.sectionsAlgebra ⊤
  letI : Algebra.FinitePresentation R Γ(X,⊤) :=
    structural_affine_globalSections_finitePresentation p
  obtain ⟨σ,hσ,φ,hφ,hclosed,hstructure⟩ :=
    finiteType_exists_polynomial_closedEmbedding R Γ(X,⊤)
  letI : Fintype σ := hσ
  let i : X ⟶ Spec (.of (MvPolynomial σ R)) :=
    X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) := hclosed
  letI : IsClosedImmersion i := by
    change IsClosedImmersion (X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    infer_instance
  have hi : i ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R))) = p := by
    dsimp only [i]
    rw [Category.assoc,hstructure]
    exact affineStructural_spec_map p
  refine ⟨σ,hσ,i,polynomialChartSchematicClosure i,polynomialChartToSchematicClosure i,
    (i ≫ optionChartSpecι σ R).imageι,polynomialChartSchematicClosureStructure i,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,hi,?_,rfl,?_⟩
  · exact (polynomialChartToSchematicClosure_structure i).trans hi
  · exact Scheme.Hom.toImage_imageι _

end VasiuICM
#print axioms VasiuICM.affineScheme_exists_retained_projective_closure
