import RequestProject.Vasiu.OriginalGenericScalarTowers
import RequestProject.Vasiu.ActualChartDifferentialTrace
import RequestProject.Vasiu.WholeChartDifferentialTraceComparison
import RequestProject.Vasiu.DominantFunctionFieldFinite

/-! Actual original differential sections on either whole finite chart:
their regular matrix trace has precisely the canonical generic trace.
Every scalar action/square and finite field degree is derived. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem actualChartDifferentialTrace_generic
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    letI := p1_isIntegral K
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let W := g ⁻¹ᵁ U
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
    letI : Nonempty U := chart_nonempty K i j hij
    letI : Nonempty W := nonempty_chart_preimage K g i j hij
    letI := sX.sectionsAlgebra W
    letI : Algebra K (P1Proj K).functionField :=
      (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI : IsScalarTower K Γ(X,W) X.functionField :=
      originalSection_generic_tower K sX W hW
    letI : IsScalarTower K (Polynomial K) (P1Proj K).functionField :=
      chartPolynomialFunctionField_original_tower K i j hij
    letI : IsScalarTower K (P1Proj K).functionField X.functionField :=
      dominantFunctionField_original_tower K sX (p1Struct K) g hg
    letI : Module.Finite (P1Proj K).functionField X.functionField :=
      finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    letI := hsep
    ∀ s : Γ(sX.kaehler,W),
      KaehlerDifferential.map K K (Polynomial K) (P1Proj K).functionField
        (actualChartDifferentialTrace K sX g hg i j hij b s) =
      FieldDifferentialTrace.traceDifferential K (P1Proj K).functionField X.functionField
        (KaehlerDifferential.map K K Γ(X,W) X.functionField
          ((affineKaehlerSectionsEquiv sX W hW).symm s)) := by
  letI := p1_isIntegral K
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  letI : Nonempty U := chart_nonempty K i j hij
  letI : Nonempty W := nonempty_chart_preimage K g i j hij
  letI := sX.sectionsAlgebra W
  letI : Algebra K (P1Proj K).functionField :=
    (Spec.preimage ((P1Proj K).fromSpecStalk (genericPoint (P1Proj K)) ≫ p1Struct K)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : IsScalarTower K Γ(X,W) X.functionField :=
    originalSection_generic_tower K sX W hW
  letI : IsScalarTower K (Polynomial K) (P1Proj K).functionField :=
    chartPolynomialFunctionField_original_tower K i j hij
  letI : IsScalarTower K (P1Proj K).functionField X.functionField :=
    dominantFunctionField_original_tower K sX (p1Struct K) g hg
  letI : Module.Finite (P1Proj K).functionField X.functionField :=
    finite_dominantFunctionFieldMap_finite g
  dsimp only
  intro hsep
  letI := hsep
  intro s
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(X,W) :=
    chartPolynomialScalar_original_tower K sX g hg i j hij
  letI : Algebra (Polynomial K) X.functionField :=
    ((X.germToFunctionField W).hom.comp (chartPolynomialScalar K g i j hij)).toAlgebra
  letI : IsScalarTower (Polynomial K) Γ(X,W) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (Polynomial K) (P1Proj K).functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (actualChart_generic_square K g i j hij).symm
  letI : IsFractionRing (Polynomial K) (P1Proj K).functionField :=
    chartPolynomialFunctionField_isFractionRing K i j hij
  letI : IsFractionRing Γ(X,W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  have hff := whole_chart_finite_free K g i j hij
  letI : Module.Finite (Polynomial K) Γ(X,W) := hff.1
  letI : Module.Free (Polynomial K) Γ(X,W) := hff.2
  let ω := (affineKaehlerSectionsEquiv sX W hW).symm s
  have hs : affineKaehlerSectionsEquiv sX W hW ω = s :=
    (affineKaehlerSectionsEquiv sX W hW).apply_symm_apply s
  rw [← hs, actualChartDifferentialTrace_on_affineKaehler]
  rw [LinearEquiv.symm_apply_apply]
  exact MatrixDifferentialTrace.differentialTrace_eq_genericTrace
    K (Polynomial K) Γ(X,W) (P1Proj K).functionField X.functionField b ω

end VasiuICM.ProjectiveLine


#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTrace_generic
