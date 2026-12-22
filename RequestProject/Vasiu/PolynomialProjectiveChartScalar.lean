import RequestProject.Vasiu.PolynomialProjectiveSpaceStructure
import RequestProject.Vasiu.ProjectiveIdealChartQuotientSections
import RequestProject.Reuse.AnthropicKaehlerModule

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (σ R : Type u) [CommRing R]

theorem polynomialProjectiveChart_fromSpec (i : σ) :
    Spec.map (Proj.awayToSection (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X R i) one_pos =
      (Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule σ R)
        (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos).fromSpec := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ R
  let U := Proj.basicOpen 𝒜 (MvPolynomial.X i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X R i) one_pos
  letI : IsAffine U := hU
  letI : IsIso U.toSpecΓ := by change IsIso hU.isoSpec.hom; infer_instance
  apply (cancel_epi U.toSpecΓ).mp
  rw [← Category.assoc,← Proj.basicOpenToSpec,hU.toSpecΓ_fromSpec]
  rw [← Proj.basicOpenIsoSpec_hom 𝒜 (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) one_pos,Proj.awayι,Iso.hom_inv_id_assoc]

theorem polynomialProjectiveChart_constant_structure (i : σ) :
    CommRingCat.ofHom (generalHomogeneousCoordinateAwayConstants (R := R) i) ≫
      Proj.awayToSection (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i) =
    (Scheme.ΓSpecIso (.of R)).inv ≫ (polynomialProjectiveSpaceToSpec σ R).appLE ⊤
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)) (by simp) := by
  let U := Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X R i) one_pos
  apply Spec.map_injective
  rw [Spec.map_comp,Spec.map_comp]
  rw [← polynomialProjectiveSpace_chart_structure σ R i,← Category.assoc,
    polynomialProjectiveChart_fromSpec]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec (polynomialProjectiveSpaceToSpec σ R)
    (isAffineOpen_top (Spec (.of R))) hU
    (show U ≤ polynomialProjectiveSpaceToSpec σ R ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at hs
  exact hs.symm

theorem projectiveIdealChartSectionMap_constant_structure
    (I : (Proj (MvPolynomial.homogeneousSubmodule σ R)).IdealSheafData) (i : σ) (r : R) :
    projectiveIdealChartSectionMap (MvPolynomial.homogeneousSubmodule σ R) I
      (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X R i) one_pos
      (generalHomogeneousCoordinateAwayConstants (R := R) i r) =
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).appLE ⊤
        (I.subschemeι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R)
          (MvPolynomial.X i)) (by simp)) r := by
  let U := Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X i)
  have hcomp : (polynomialProjectiveSpaceToSpec σ R).appLE ⊤ U (by simp) ≫ I.subschemeι.app U =
      (I.subschemeι ≫ polynomialProjectiveSpaceToSpec σ R).appLE ⊤ (I.subschemeι ⁻¹ᵁ U) (by simp) := by
    rw [I.subschemeι.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  have hmaps := congrArg (fun f => f ≫ I.subschemeι.app U)
    (polynomialProjectiveChart_constant_structure σ R i)
  try dsimp only at hmaps
  simp only [Category.assoc] at hmaps
  rw [hcomp] at hmaps
  exact ConcreteCategory.congr_hom hmaps r

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveChart_constant_structure
#print axioms VasiuICM.projectiveIdealChartSectionMap_constant_structure
