import RequestProject.Vasiu.PolynomialProjectiveOverlapLaurentScalar
import RequestProject.Vasiu.PolynomialProjectiveGlobalCechKernel
import RequestProject.Reuse.AnthropicKaehlerModule

/-! The constructed overlap constants are exactly the ORIGINAL structural
ΓSpecIso.inv followed by p.appLE, not merely a transported R-action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem polynomialProjectiveOverlap_fromSpec (hJ : J.Nonempty) :
    Spec.map (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
      (partialLaurentDenominator N J R)) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R)
        (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ) =
      (Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
        (partialLaurentDenominator N J R) (partialLaurentDenominator_homogeneous N J R)
        (Finset.card_pos.mpr hJ)).fromSpec := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin N) R
  let f := partialLaurentDenominator N J R
  let U := Proj.basicOpen 𝒜 f
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _
    (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ)
  letI : IsAffine U := hU
  letI : IsIso U.toSpecΓ := by change IsIso hU.isoSpec.hom; infer_instance
  apply (cancel_epi U.toSpecΓ).mp
  rw [← Category.assoc,← Proj.basicOpenToSpec,hU.toSpecΓ_fromSpec]
  rw [← Proj.basicOpenIsoSpec_hom 𝒜 f (partialLaurentDenominator_homogeneous N J R)
    (Finset.card_pos.mpr hJ),Proj.awayι,Iso.hom_inv_id_assoc]

theorem polynomialProjectiveOverlap_constant_structure (hJ : J.Nonempty) :
    CommRingCat.ofHom (polynomialProjectiveOverlapConstants N J R) =
      (Scheme.ΓSpecIso (.of R)).inv ≫ (polynomialProjectiveStructure N R).appLE ⊤
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
          (partialLaurentDenominator N J R)) (by simp) := by
  let U := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _
    (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ)
  change CommRingCat.ofHom (partialLaurentHomogeneousAwayConstants N J R) ≫
    Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
      (partialLaurentDenominator N J R) = _
  apply Spec.map_injective
  rw [Spec.map_comp,Spec.map_comp]
  rw [← polynomialProjectiveOverlap_chart_structure N J R hJ,← Category.assoc,
    polynomialProjectiveOverlap_fromSpec N J R hJ]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec (polynomialProjectiveStructure N R)
    (isAffineOpen_top (Spec (.of R))) hU
    (show U ≤ polynomialProjectiveStructure N R ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at hs
  exact hs.symm

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveOverlap_constant_structure
