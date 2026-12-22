import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Functorial endomorphisms and automorphisms of the SAME literal affine
limit apex. Compatibility is explicit only in this helper; concrete residual
actions must discharge it using their actual transition equivariance. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPrescribedStageMap
    (a : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      (originalPrescribedDrinfeldDiagram R).obj (op i) ⟶
        (originalPrescribedDrinfeldDiagram R).obj (op i))
    (ha : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
      a j ≫ (originalPrescribedDrinfeldDiagram R).map (homOfLE h).op =
        (originalPrescribedDrinfeldDiagram R).map (homOfLE h).op ≫ a i) :
    originalPrescribedDrinfeldDiagram R ⟶ originalPrescribedDrinfeldDiagram R where
  app i := a i.unop
  naturality {i j} f := by
    have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
    rw [hf]
    exact (ha (leOfHom f.unop)).symm

def originalPrescribedLimitMap
    (a : originalPrescribedDrinfeldDiagram R ⟶ originalPrescribedDrinfeldDiagram R) :
    originalPrescribedDrinfeldLimitScheme R ⟶ originalPrescribedDrinfeldLimitScheme R :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).map
    (originalPrescribedDrinfeldLimitCone R) a

@[reassoc] theorem originalPrescribedLimitMap_projection
    (a : originalPrescribedDrinfeldDiagram R ⟶ originalPrescribedDrinfeldDiagram R)
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedLimitMap R a ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ a.app (op i) :=
  (originalPrescribedDrinfeldLimitCone_isLimit R).map_π
    (originalPrescribedDrinfeldLimitCone R) a (op i)

theorem originalPrescribedLimitMap_id :
    originalPrescribedLimitMap R (𝟙 (originalPrescribedDrinfeldDiagram R)) = 𝟙 _ := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change originalPrescribedLimitMap R _ ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    (𝟙 (originalPrescribedDrinfeldLimitScheme R)) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [originalPrescribedLimitMap_projection]
  change originalPrescribedDrinfeldLimitProjection R i.unop ≫
    (𝟙 (Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R i.unop.val i.unop.property).carrier))) =
      (𝟙 (originalPrescribedDrinfeldLimitScheme R)) ≫ originalPrescribedDrinfeldLimitProjection R i.unop
  rw [Category.comp_id,Category.id_comp]

theorem originalPrescribedLimitMap_comp
    (a b : originalPrescribedDrinfeldDiagram R ⟶ originalPrescribedDrinfeldDiagram R) :
    originalPrescribedLimitMap R (a ≫ b) =
      originalPrescribedLimitMap R a ≫ originalPrescribedLimitMap R b := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
  intro i
  change originalPrescribedLimitMap R (a ≫ b) ≫ originalPrescribedDrinfeldLimitProjection R i.unop =
    (originalPrescribedLimitMap R a ≫ originalPrescribedLimitMap R b) ≫
      originalPrescribedDrinfeldLimitProjection R i.unop
  rw [originalPrescribedLimitMap_projection,Category.assoc,
    originalPrescribedLimitMap_projection,← Category.assoc,originalPrescribedLimitMap_projection]
  simp only [NatTrans.comp_app,Category.assoc]

def originalPrescribedLimitIso
    (e : originalPrescribedDrinfeldDiagram R ≅ originalPrescribedDrinfeldDiagram R) :
    originalPrescribedDrinfeldLimitScheme R ≅ originalPrescribedDrinfeldLimitScheme R where
  hom := originalPrescribedLimitMap R e.hom
  inv := originalPrescribedLimitMap R e.inv
  hom_inv_id := by rw [← originalPrescribedLimitMap_comp,e.hom_inv_id,originalPrescribedLimitMap_id]
  inv_hom_id := by rw [← originalPrescribedLimitMap_comp,e.inv_hom_id,originalPrescribedLimitMap_id]

@[reassoc] theorem originalPrescribedLimitIso_projection
    (e : originalPrescribedDrinfeldDiagram R ≅ originalPrescribedDrinfeldDiagram R)
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedLimitIso R e).hom ≫ originalPrescribedDrinfeldLimitProjection R i =
      originalPrescribedDrinfeldLimitProjection R i ≫ e.hom.app (op i) :=
  originalPrescribedLimitMap_projection R e.hom i

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitMap_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitMap_comp
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitIso
