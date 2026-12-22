import RequestProject.Vasiu.ProjectiveFunctionFieldRatFunc
import RequestProject.Vasiu.ProjectiveChartScalarCompatibility

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.ProjectiveLine

/-- Original structural coefficients commute with the actual generic germ. -/
theorem structuralSectionMap_generic (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (X.germToFunctionField U).hom.comp (structuralSectionMap K sX U) =
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ sX.appLE ⊤ U (by simp) ≫
    X.germToFunctionField U) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,Spec.map_preimage]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec sX
    (isAffineOpen_top (Spec (.of K))) hU (show U ≤ sX ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top,Scheme.isoSpec_Spec_inv] at hs
  rw [hs,← Category.assoc]
  change hU.fromSpecStalk
    (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using! ‹Nonempty U›)) ≫ sX = _
  rw [hU.fromSpecStalk_eq_fromSpecStalk]

theorem zeroChartPolynomialFunctionField_comp_C (K : Type u) [Field K] :
    letI := p1_isIntegral K
    (zeroChartPolynomialFunctionFieldMap K).comp Polynomial.C =
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom := by
  letI := p1_isIntegral K
  letI := zeroChart_nonempty K
  have hc : (chartPolynomialRingEquiv K 0 1 (by decide)).toRingHom.comp Polynomial.C =
      structuralSectionMap K (p1Struct K) (Proj.basicOpen (P1Grading K) (Xc 0)) := by
    ext k
    have he : (chartEquiv (R := K) 0 1 (by decide)).symm (Polynomial.C k) = cst (R := K) (Xc 0) k := by
      apply (chartEquiv (R := K) 0 1 (by decide)).injective
      rw [RingEquiv.apply_symm_apply,chartEquiv_cst]
    change Proj.awayToSection _ _ ((chartEquiv (R := K) 0 1 (by decide)).symm (Polynomial.C k)) = _
    rw [he]
    exact ConcreteCategory.congr_hom (chart_constant_structure K 0) k
  change (((P1Proj K).germToFunctionField _).hom.comp
    (chartPolynomialRingEquiv K 0 1 (by decide)).toRingHom).comp Polynomial.C = _
  rw [RingHom.comp_assoc,hc]
  exact structuralSectionMap_generic K (p1Struct K) _
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem 0) one_pos)

/-- Upgrade the SAME actual generic-field identification to the ORIGINAL
structural K action, preserving all polynomials and the literal coordinate. -/
theorem exists_projectiveFunctionField_ratFuncAlgEquiv (K : Type u) [Field K] :
    letI := p1_isIntegral K
    letI := zeroChart_nonempty K
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    ∃ e : (P1Proj K).functionField ≃ₐ[K] RatFunc K,
      (∀ p,e (zeroChartPolynomialFunctionFieldMap K p) = algebraMap (Polynomial K) (RatFunc K) p) ∧
      e ((P1Proj K).germToFunctionField (Proj.basicOpen (P1Grading K) (Xc 0))
        (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))) = RatFunc.X := by
  letI := p1_isIntegral K
  letI := zeroChart_nonempty K
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI := (zeroChartPolynomialFunctionFieldMap K).toAlgebra
  obtain ⟨e,he,hX⟩ := exists_projectiveFunctionField_ratFuncEquiv K
  let eK : (P1Proj K).functionField ≃ₐ[K] RatFunc K :=
    { e.toRingEquiv with
      commutes' := fun k => by
        have hk := RingHom.congr_fun (zeroChartPolynomialFunctionField_comp_C K) k
        change e ((Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom k) = _
        rw [← hk]
        change e (zeroChartPolynomialFunctionFieldMap K (Polynomial.C k)) = _
        rw [he]
        exact RatFunc.algebraMap_C k }
  exact ⟨eK,he,hX⟩

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.zeroChartPolynomialFunctionField_comp_C
#print axioms VasiuICM.ProjectiveLine.exists_projectiveFunctionField_ratFuncAlgEquiv
