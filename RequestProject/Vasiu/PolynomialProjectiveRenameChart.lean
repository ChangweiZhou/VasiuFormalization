import RequestProject.Vasiu.PolynomialCoordinateOverlapRename
import RequestProject.Vasiu.PolynomialProjectiveCoordinateAtlas

/-! Actual renamed chart maps and their overlap agreement. Every affine map
comes from the produced literal rename equivalence, not a supplied chart iso. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ τ : Type v} (R : Type u) [CommRing R]

def polynomialProjectiveRenameChart (e : σ ≃ τ) (j : σ) :
    Spec (.of (polynomialCoordinateChartRing σ R j)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule τ R) :=
  Spec.map (CommRingCat.ofHom (polynomialCoordinateRenameEquiv R e j).symm.toRingHom) ≫
    Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R (e j)) (by decide : 0 < (1:ℕ))

theorem polynomialProjectiveRenameChart_overlap (e : σ ≃ τ) (i j : σ) :
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapLeft (R := R) i j)) ≫
      polynomialProjectiveRenameChart R e i =
    Spec.map (CommRingCat.ofHom (polynomialCoordinateOverlapRight (R := R) i j)) ≫
      polynomialProjectiveRenameChart R e j := by
  have hleft :
      (polynomialCoordinateOverlapLeft (R := R) i j).comp
        (polynomialCoordinateRenameEquiv R e i).symm.toRingHom =
      (polynomialCoordinateOverlapRenameEquiv R e i j).symm.toRingHom.comp
        (polynomialCoordinateOverlapLeft (R := R) (e i) (e j)) :=
    RingHom.ext fun z => (polynomialCoordinateOverlapRename_left_symm R e i j z).symm
  have hright :
      (polynomialCoordinateOverlapRight (R := R) i j).comp
        (polynomialCoordinateRenameEquiv R e j).symm.toRingHom =
      (polynomialCoordinateOverlapRenameEquiv R e i j).symm.toRingHom.comp
        (polynomialCoordinateOverlapRight (R := R) (e i) (e j)) :=
    RingHom.ext fun z => (polynomialCoordinateOverlapRename_right_symm R e i j z).symm
  unfold polynomialProjectiveRenameChart
  rw [← Category.assoc,← Spec.map_comp,← Category.assoc,← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((polynomialCoordinateOverlapLeft (R := R) i j).comp
      (polynomialCoordinateRenameEquiv R e i).symm.toRingHom)) ≫ _ =
    Spec.map (CommRingCat.ofHom ((polynomialCoordinateOverlapRight (R := R) i j).comp
      (polynomialCoordinateRenameEquiv R e j).symm.toRingHom)) ≫ _
  rw [hleft,hright,CommRingCat.ofHom_comp,CommRingCat.ofHom_comp,
    Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc]
  congr 1
  simp only [polynomialCoordinateOverlapLeft,polynomialCoordinateOverlapRight,
    Proj.SpecMap_awayMap_awayι]

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveRenameChart_overlap
