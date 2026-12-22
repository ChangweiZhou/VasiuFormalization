import RequestProject.Vasiu.ActualChartFunctionFieldBasis
import RequestProject.Vasiu.OriginalChartScalarTower
import RequestProject.Vasiu.ProjectiveFunctionFieldScalarCompatibility

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original structural K-actions form the actual chart/generic scalar
towers. No scalar compatibility is supplied as an extra premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem originalSection_generic_tower (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := sX.sectionsAlgebra U
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    IsScalarTower K Γ(X,U) X.functionField := by
  letI := sX.sectionsAlgebra U
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  exact (structuralSectionMap_generic K sX U hU).symm

theorem chartPolynomialFunctionField_comp_C (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    (chartPolynomialFunctionFieldMap K i j hij).comp Polynomial.C =
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom := by
  letI := p1_isIntegral K
  letI := chart_nonempty K i j hij
  have hc : (chartPolynomialRingEquiv K i j hij).toRingHom.comp Polynomial.C =
      structuralSectionMap K (p1Struct K) (Proj.basicOpen (P1Grading K) (Xc i)) := by
    ext k
    have he : (chartEquiv (R := K) i j hij).symm (Polynomial.C k) = cst (R := K) (Xc i) k := by
      apply (chartEquiv (R := K) i j hij).injective
      rw [RingEquiv.apply_symm_apply, chartEquiv_cst]
    change Proj.awayToSection _ _ ((chartEquiv (R := K) i j hij).symm (Polynomial.C k)) = _
    rw [he]
    exact ConcreteCategory.congr_hom (chart_constant_structure K i) k
  change (((P1Proj K).germToFunctionField _).hom.comp
    (chartPolynomialRingEquiv K i j hij).toRingHom).comp Polynomial.C = _
  rw [RingHom.comp_assoc,hc]
  exact structuralSectionMap_generic K (p1Struct K) _
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos)

theorem chartPolynomialFunctionField_original_tower (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    IsScalarTower K (Polynomial K) (P1Proj K).functionField := by
  letI := p1_isIntegral K
  letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  exact (chartPolynomialFunctionField_comp_C K i j hij).symm

theorem dominantFunctionField_original_tower (K : Type u) [Field K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (.of K)) (sY : Y ⟶ Spec (.of K))
    (g : X ⟶ Y) [IsDominant g] (hbase : g ≫ sY = sX) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI : Algebra K Y.functionField :=
      (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    IsScalarTower K Y.functionField X.functionField := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI : Algebra K Y.functionField :=
    (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ sY)).hom.toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  exact (CommRingCat.hom_ext_iff.mp
    (dominantFunctionFieldMap_base_comp g K sX sY hbase)).symm

end VasiuICM.ProjectiveLine


#print axioms VasiuICM.ProjectiveLine.originalSection_generic_tower
#print axioms VasiuICM.ProjectiveLine.chartPolynomialFunctionField_original_tower
#print axioms VasiuICM.ProjectiveLine.dominantFunctionField_original_tower
