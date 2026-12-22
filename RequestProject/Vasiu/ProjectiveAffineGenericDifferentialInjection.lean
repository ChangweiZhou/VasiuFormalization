import RequestProject.Vasiu.EtalePolynomialDifferentialInjection
import RequestProject.Vasiu.OriginalGenericScalarTowers
import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import Mathlib.AlgebraicGeometry.Morphisms.Etale

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
namespace VasiuICM

namespace ProjectiveLine

def chartSubopenPolynomialMap (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i)) : Polynomial K →+* Γ(P1Proj K,V) :=
  ((P1Proj K).presheaf.map (homOfLE hV).op).hom.comp
    (chartPolynomialRingEquiv K i j hij).toRingHom

lemma chartSubopenPolynomialMap_etale (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i)) (hVa : IsAffineOpen V) :
    (chartSubopenPolynomialMap K i j hij V hV).Etale := by
  have hr := Scheme.Hom.etale_appLE (𝟙 (P1Proj K))
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos) hVa
    (show V ≤ (𝟙 (P1Proj K)) ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i) from hV)
  have hr' : ((P1Proj K).presheaf.map (homOfLE hV).op).hom.Etale := by
    simpa only [Scheme.Hom.appLE,Scheme.Hom.id_app,Category.id_comp] using! hr
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (chartPolynomialRingEquiv K i j hij).bijective) hr'

lemma chartSubopenPolynomialMap_comp_C (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i)) :
    (chartSubopenPolynomialMap K i j hij V hV).comp Polynomial.C =
      structuralSectionMap K (p1Struct K) V := by
  ext k
  have he : (chartEquiv (R := K) i j hij).symm (Polynomial.C k) = cst (R := K) (Xc i) k := by
    apply (chartEquiv (R := K) i j hij).injective
    rw [RingEquiv.apply_symm_apply,chartEquiv_cst]
  have hc := ConcreteCategory.congr_hom (chart_constant_structure K i) k
  change Proj.awayToSection (P1Grading K) (Xc i) (cst (R := K) (Xc i) k) =
    structuralSectionMap K (p1Struct K) (Proj.basicOpen (P1Grading K) (Xc i)) k at hc
  have hn : ((Scheme.ΓSpecIso (.of K)).inv ≫
      (p1Struct K).appLE ⊤ (Proj.basicOpen (P1Grading K) (Xc i)) (by simp)) ≫
        (P1Proj K).presheaf.map (homOfLE hV).op =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (p1Struct K).appLE ⊤ V (by simp) := by
    rw [Category.assoc,Scheme.Hom.appLE_map]
  change (P1Proj K).presheaf.map (homOfLE hV).op
    (Proj.awayToSection _ _ ((chartEquiv (R := K) i j hij).symm (Polynomial.C k))) = _
  rw [he,hc]
  have hnk := congrArg (fun φ : CommRingCat.of K ⟶ Γ(P1Proj K,V) => φ.hom k) hn
  dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnk
  change (P1Proj K).presheaf.map (homOfLE hV).op
      (structuralSectionMap K (p1Struct K) (Proj.basicOpen (P1Grading K) (Xc i)) k) =
    structuralSectionMap K (p1Struct K) V k at hnk
  exact hnk

lemma chartSubopenPolynomial_scalarTower (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i)) :
    letI := (p1Struct K).sectionsAlgebra V
    letI := (chartSubopenPolynomialMap K i j hij V hV).toAlgebra
    IsScalarTower K (Polynomial K) Γ(P1Proj K,V) := by
  letI := (p1Struct K).sectionsAlgebra V
  letI := (chartSubopenPolynomialMap K i j hij V hV).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' (chartSubopenPolynomialMap_comp_C K i j hij V hV).symm

/-- ANY nonempty affine subopen of either chart has injective original
restriction to the SAME generic differential module. No principal-open,
localization-comparison, frame, or injectivity premise is assumed. -/
theorem affineSubopen_genericDifferential_injective (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (V : (P1Proj K).Opens)
    (hV : V ≤ Proj.basicOpen (P1Grading K) (Xc i)) (hVa : IsAffineOpen V) [Nonempty V] :
    letI := p1_isIntegral K
    letI := (p1Struct K).sectionsAlgebra V
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI := originalSection_generic_tower K (p1Struct K) V hVa
    Function.Injective (KaehlerDifferential.map K K Γ(P1Proj K,V) (P1Proj K).functionField) := by
  letI := p1_isIntegral K
  letI := (p1Struct K).sectionsAlgebra V
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI := originalSection_generic_tower K (p1Struct K) V hVa
  letI := (chartSubopenPolynomialMap K i j hij V hV).toAlgebra
  letI := chartSubopenPolynomial_scalarTower K i j hij V hV
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,V) :=
    (chartSubopenPolynomialMap_etale K i j hij V hV hVa).toAlgebra
  letI := functionField_isFractionRing_of_isAffineOpen (P1Proj K) V hVa
  exact etalePolynomial_genericDifferential_injective K Γ(P1Proj K,V) (P1Proj K).functionField

end ProjectiveLine
end VasiuICM
#print axioms VasiuICM.ProjectiveLine.chartSubopenPolynomialMap_etale
#print axioms VasiuICM.ProjectiveLine.affineSubopen_genericDifferential_injective
