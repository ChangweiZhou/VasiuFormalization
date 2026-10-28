import RequestProject.Vasiu.PolynomialProjectiveSpaceStructure
import RequestProject.Vasiu.OptionHomogeneousChartPolynomialEquiv

/-! The constructed standard affine polynomial chart is an actual open
immersion into polynomial projective space, over the literal coefficient base. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (ι R : Type u) [CommRing R]

def optionChartSpecι : Spec (.of (MvPolynomial ι R)) ⟶
    Proj (MvPolynomial.homogeneousSubmodule (Option ι) R) :=
  Spec.map (CommRingCat.ofHom (optionHomogeneousChartPolynomialEquiv (ι := ι) (R := R)).toRingHom) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Option ι) R) (MvPolynomial.X none)
      (MvPolynomial.isHomogeneous_X R none) one_pos

instance optionChartSpecι_isOpenImmersion : IsOpenImmersion (optionChartSpecι ι R) := by
  haveI : IsIso (CommRingCat.ofHom
      (optionHomogeneousChartPolynomialEquiv (ι := ι) (R := R)).toRingHom) :=
    (optionHomogeneousChartPolynomialEquiv (ι := ι) (R := R)).toCommRingCatIso.isIso_hom
  unfold optionChartSpecι
  infer_instance

theorem optionChartSpecι_structure :
    optionChartSpecι ι R ≫ polynomialProjectiveSpaceToSpec (Option ι) R =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R))) := by
  rw [optionChartSpecι,Category.assoc,polynomialProjectiveSpace_chart_structure,← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((optionHomogeneousChartPolynomialEquiv (ι := ι) (R := R)).toRingHom.comp
      (generalHomogeneousCoordinateAwayConstants none))) = _
  rw [optionHomogeneousChartPolynomialEquiv_constants]
  rfl

end VasiuICM
#print axioms VasiuICM.optionChartSpecι
#print axioms VasiuICM.optionChartSpecι_structure
