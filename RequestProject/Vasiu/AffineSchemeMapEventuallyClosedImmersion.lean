import RequestProject.Vasiu.AffineCoefficientBaseChangeNaturality
import RequestProject.Vasiu.AffineStructuralSectionsFinitePresentation
import RequestProject.Vasiu.FiniteTypeAffineMapEventuallyClosedImmersion

/-! Eventual closed immersion for an actual fixed affine-scheme morphism.
The coefficient maps are its literal pullback maps and the section algebra
uses the structural ΓSpec transport, not a new affine model. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
    (f : X ⟶ Y) (hf : f ≫ q = p)

theorem affineCoefficientBaseChangeMap_closedImmersion_iff
    (E : Type u) [CommRing E] [Algebra D E] :
    letI := p.sectionsAlgebra ⊤
    letI := q.sectionsAlgebra ⊤
    IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E) ↔
      IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id E E)
          (affineStructuralSectionMap p q f hf)).toRingHom)) := by
  letI := p.sectionsAlgebra ⊤
  letI := q.sectionsAlgebra ⊤
  constructor
  · intro h
    letI := h
    have hh : IsClosedImmersion ((affineCoefficientBaseChangeIso p E).hom ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id E E)
          (affineStructuralSectionMap p q f hf)).toRingHom)) := by
      rw [affineCoefficientBaseChangeIso_naturality]
      infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (affineCoefficientBaseChangeIso p E).hom _).mp hh
  · intro h
    letI := h
    have hh : IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E ≫
        (affineCoefficientBaseChangeIso q E).hom) := by
      rw [← affineCoefficientBaseChangeIso_naturality]
      infer_instance
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)
      (affineCoefficientBaseChangeMap p q f hf E) (affineCoefficientBaseChangeIso q E).hom).mp hh

/-- Source finite presentation supplies the finite-type section algebra needed
for finite-generator surjectivity descent. No flatness or properness is assumed. -/
theorem affineSchemeMap_eventually_closedImmersion
    [LocallyOfFinitePresentation p]
    {R : Type u} [CommRing R] [Algebra D R]
    (E0 : Subalgebra D R) (hE0 : E0.FG)
    [IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf R)] :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E) := by
  letI := p.sectionsAlgebra ⊤
  letI := q.sectionsAlgebra ⊤
  letI := structural_affine_globalSections_finitePresentation p
  let φ := affineStructuralSectionMap p q f hf
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id R R) φ).toRingHom)) :=
    (affineCoefficientBaseChangeMap_closedImmersion_iff p q f hf R).mp inferInstance
  obtain ⟨E,hE0E,hE,hclosed⟩ := finite_type_affineMap_eventually_closedImmersion φ E0 hE0
  exact ⟨E,hE0E,hE,(affineCoefficientBaseChangeMap_closedImmersion_iff p q f hf E).mpr hclosed⟩

end VasiuICM
#print axioms VasiuICM.affineCoefficientBaseChangeMap_closedImmersion_iff
#print axioms VasiuICM.affineSchemeMap_eventually_closedImmersion
