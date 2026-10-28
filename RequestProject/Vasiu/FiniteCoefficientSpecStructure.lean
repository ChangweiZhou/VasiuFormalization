import RequestProject.Vasiu.FiniteCoefficientSpecLimit

/-! Literal structural maps of the finite coefficient inverse system. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM
variable (D R : Type u) [CommRing D] [CommRing R] [Algebra D R]

def finiteCoefficientSpecStructure : finiteCoefficientSpecDiagram D R ⟶
    (Functor.const (FiniteCoefficientIndex D R)ᵒᵖ).obj (Spec (.of D)) where
  app E := Spec.map (CommRingCat.ofHom (algebraMap D E.unop.1))
  naturality {E F} h := by
    simp only [Functor.const_obj_map,Category.comp_id]
    change Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (leOfHom h.unop)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap D F.unop.1)) =
        Spec.map (CommRingCat.ofHom (algebraMap D E.unop.1))
    rw [← Spec.map_comp]
    rfl

theorem finiteCoefficientSpecCone_structure :
    (finiteCoefficientSpecCone D R).π ≫ finiteCoefficientSpecStructure D R =
      (Functor.const (FiniteCoefficientIndex D R)ᵒᵖ).map
        (Spec.map (CommRingCat.ofHom (algebraMap D R))) := by
  ext E
  change Spec.map (CommRingCat.ofHom E.unop.1.val.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap D E.unop.1)) =
      Spec.map (CommRingCat.ofHom (algebraMap D R))
  rw [← Spec.map_comp]
  rfl

end VasiuICM
#print axioms VasiuICM.finiteCoefficientSpecCone_structure
