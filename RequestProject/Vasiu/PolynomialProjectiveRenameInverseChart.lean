import RequestProject.Vasiu.PolynomialProjectiveRenameChart

/-! Reverse chart maps use the inverses of the SAME produced affine maps;
no transport along e.symm(e j)=j is needed. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type v} (R : Type u) [CommRing R]

def polynomialProjectiveRenameInverseChart (e : σ ≃ τ) (j : σ) :
    Spec (.of (polynomialCoordinateChartRing τ R (e j))) ⟶
      Proj (MvPolynomial.homogeneousSubmodule σ R) :=
  Spec.map (CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).toRingHom) ≫
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) one_pos

theorem polynomialProjectiveRenameInverseChart_overlap (e : σ ≃ τ) (i j : σ) :
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapLeft (R := R) (e i) (e j))) ≫
      polynomialProjectiveRenameInverseChart R e i =
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapRight (R := R) (e i) (e j))) ≫
      polynomialProjectiveRenameInverseChart R e j := by
  have hleft :
      (polynomialCoordinateOverlapLeft (R := R) (e i) (e j)).comp
        (polynomialCoordinateRenameEquiv R e i).toRingHom =
      (polynomialCoordinateOverlapRenameEquiv R e i j).toRingHom.comp
        (polynomialCoordinateOverlapLeft (R := R) i j) :=
    RingHom.ext fun z => (polynomialCoordinateOverlapRename_left R e i j z).symm
  have hright :
      (polynomialCoordinateOverlapRight (R := R) (e i) (e j)).comp
        (polynomialCoordinateRenameEquiv R e j).toRingHom =
      (polynomialCoordinateOverlapRenameEquiv R e i j).toRingHom.comp
        (polynomialCoordinateOverlapRight (R := R) i j) :=
    RingHom.ext fun z => (polynomialCoordinateOverlapRename_right R e i j z).symm
  unfold polynomialProjectiveRenameInverseChart
  rw [← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((polynomialCoordinateOverlapLeft (R := R) (e i) (e j)).comp
      (polynomialCoordinateRenameEquiv R e i).toRingHom)) ≫ _ =
    Spec.map (CommRingCat.ofHom ((polynomialCoordinateOverlapRight (R := R) (e i) (e j)).comp
      (polynomialCoordinateRenameEquiv R e j).toRingHom)) ≫ _
  rw [hleft,hright,CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,
    Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc]
  congr 1
  simp only [polynomialCoordinateOverlapLeft,polynomialCoordinateOverlapRight,
    Proj.SpecMap_awayMap_awayι]

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveRenameInverseChart_overlap
