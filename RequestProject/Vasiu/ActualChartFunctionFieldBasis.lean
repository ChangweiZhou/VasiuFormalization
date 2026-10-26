import RequestProject.Vasiu.FiniteProjectiveChartFree
import RequestProject.Vasiu.WholeChartFractionBasis
import RequestProject.Vasiu.DominantFunctionFieldNaturality

/-! Both actual polynomial charts: the original generic stalk is their base
fraction field, and a basis of each whole affine preimage gives an actual
generic-field basis. The scalar towers are derived, not supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem chart_nonempty (K : Type u) [Field K] (i j : Fin 2) (hij : i ≠ j) :
    Nonempty (Proj.basicOpen (P1Grading K) (Xc i)) :=
  nonempty_chart_preimage K (𝟙 (P1Proj K)) i j hij

def chartPolynomialFunctionFieldMap (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    Polynomial K →+* (P1Proj K).functionField := by
  letI := p1_isIntegral K
  letI := chart_nonempty K i j hij
  exact ((P1Proj K).germToFunctionField
    (Proj.basicOpen (P1Grading K) (Xc i))).hom.comp
      (chartPolynomialRingEquiv K i j hij).toRingHom

theorem chartPolynomialFunctionField_isFractionRing (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
    IsFractionRing (Polynomial K) (P1Proj K).functionField := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  letI : Nonempty U := chart_nonempty K i j hij
  letI := functionField_isFractionRing_of_isAffineOpen (P1Proj K) U
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos)
  exact (IsFractionRing.isFractionRing_iff_of_base_ringEquiv
    (S := (P1Proj K).functionField) (chartPolynomialRingEquiv K i j hij).symm).mp
      inferInstance

theorem actualChart_generic_square (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ P1Proj K) [Surjective g]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := p1_isIntegral K
    letI := nonempty_chart_preimage K g i j hij
    (dominantFunctionFieldMap g).hom.comp (chartPolynomialFunctionFieldMap K i j hij) =
      (X.germToFunctionField (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))).hom.comp
        (chartPolynomialScalar K g i j hij) := by
  letI := p1_isIntegral K
  letI := chart_nonempty K i j hij
  letI := nonempty_chart_preimage K g i j hij
  apply RingHom.ext
  intro p
  exact ConcreteCategory.congr_hom
    (dominantFunctionFieldMap_germ g (Proj.basicOpen (P1Grading K) (Xc i)))
      (chartPolynomialRingEquiv K i j hij p)

theorem exists_actualChartFunctionFieldBasis (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (i j : Fin 2) (hij : i ≠ j) {ι : Type*}
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    letI := p1_isIntegral K
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI := nonempty_chart_preimage K g i j hij
    ∃ bF : Module.Basis ι (P1Proj K).functionField X.functionField,
      ∀ k, bF k = X.germToFunctionField
        (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) (b k) := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  letI : Nonempty U := chart_nonempty K i j hij
  letI : Nonempty W := nonempty_chart_preimage K g i j hij
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : Algebra (Polynomial K) X.functionField :=
    ((X.germToFunctionField W).hom.comp (chartPolynomialScalar K g i j hij)).toAlgebra
  letI : IsScalarTower (Polynomial K) Γ(X, W) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (Polynomial K) (P1Proj K).functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (actualChart_generic_square K g i j hij).symm
  letI : IsFractionRing (Polynomial K) (P1Proj K).functionField :=
    chartPolynomialFunctionField_isFractionRing K i j hij
  letI : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W
      ((Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g)
  have hff := whole_chart_finite_free K g i j hij
  letI : Module.Finite (Polynomial K) Γ(X, W) := hff.1
  letI : Module.Free (Polynomial K) Γ(X, W) := hff.2
  let bF := RationalExtension.wholeChartFractionBasis (Polynomial K) Γ(X, W)
    (P1Proj K).functionField X.functionField b
  refine ⟨bF, ?_⟩
  intro k
  exact RationalExtension.wholeChartFractionBasis_apply (Polynomial K) Γ(X, W)
    (P1Proj K).functionField X.functionField b k

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.actualChart_generic_square
#print axioms VasiuICM.ProjectiveLine.exists_actualChartFunctionFieldBasis
