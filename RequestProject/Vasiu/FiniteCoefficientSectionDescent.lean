import RequestProject.Vasiu.FiniteCoefficientSpecStructure

/-! Actual section-points descend through the constructed finite coefficient
limit by native finite-presentation morphism descent. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]

 theorem exists_finite_coefficient_stage_point
    {X : Scheme.{u}} (p : X ⟶ Spec (.of D)) [LocallyOfFinitePresentation p]
    (a : Spec (.of R) ⟶ X)
    (ha : a ≫ p = Spec.map (CommRingCat.ofHom (algebraMap D R))) :
    ∃ E : Subalgebra D R, E.FG ∧
      ∃ aE : Spec (.of E) ⟶ X,
        Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ aE = a ∧
        aE ≫ p = Spec.map (CommRingCat.ofHom (algebraMap D E)) := by
  obtain ⟨i,g,hg,hgp⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (finiteCoefficientSpecDiagram D R) (finiteCoefficientSpecStructure D R) p
    (finiteCoefficientSpecCone D R) (finiteCoefficientSpecConeIsLimit D R) a
    (by simpa only [ha] using! finiteCoefficientSpecCone_structure D R)
  exact ⟨i.unop.1,i.unop.2,g,hg,hgp⟩

end VasiuICM
#print axioms VasiuICM.exists_finite_coefficient_stage_point
