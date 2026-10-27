import RequestProject.Vasiu.ActualChartPrincipalTraceAdjoint
import RequestProject.Vasiu.ActualChartFrameTraceFunctional
import RequestProject.Vasiu.TraceFunctionalMultiple
import RequestProject.Vasiu.ActualChartOriginalNoetherCoefficient
import RequestProject.Vasiu.NoetherImageNativeDifferent
import RequestProject.Vasiu.ActualChartDedekindClosure
import RequestProject.Vasiu.DominantFunctionFieldFinite

/-! The derived principal adjoint is the coefficient of the actual regular
differential trace on the SAME original global-frame sections. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

 theorem exists_actualChart_regularTraceAdjoint
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (ω : Γ(sX.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    letI := p1_isIntegral K
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI : Nonempty W := nonempty_chart_preimage K g i j hij
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
    letI := (dominantFunctionFieldMap g).hom.toAlgebra
    letI : Module.Finite (P1Proj K).functionField X.functionField :=
      finite_dominantFunctionFieldMap_finite g
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField X.functionField,
    ∃ L : Γ(X, W) ≃ₗ[Polynomial K] (Γ(X, W) →ₗ[Polynomial K] Polynomial K),
      ∀ a c : Γ(X,W),
        KaehlerDifferential.polynomialEquiv K
          (actualChartDifferentialTrace K sX g hg i j hij b
            ((a*c) • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)) =
          L a c := by
  letI := p1_isIntegral K
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
  letI : Nonempty W := nonempty_chart_preimage K g i j hij
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := (chartPolynomialFunctionFieldMap K i j hij).toAlgebra
  letI := (dominantFunctionFieldMap g).hom.toAlgebra
  letI : Module.Finite (P1Proj K).functionField X.functionField :=
    finite_dominantFunctionFieldMap_finite g
  dsimp only
  intro hsep
  letI := hsep
  let h := actualChartOriginalDifferentialCoefficient K sX ω hω g i j hij
  letI := sX.sectionsAlgebra W
  letI : Algebra (Polynomial K) X.functionField :=
    ((X.germToFunctionField W).hom.comp (chartPolynomialScalar K g i j hij)).toAlgebra
  letI : IsScalarTower (Polynomial K) Γ(X, W) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (Polynomial K) (P1Proj K).functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' (actualChart_generic_square K g i j hij).symm
  letI : IsFractionRing (Polynomial K) (P1Proj K).functionField :=
    chartPolynomialFunctionField_isFractionRing K i j hij
  have hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  letI : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  letI : Module.Finite (Polynomial K) Γ(X, W) :=
    (whole_chart_finite_free K g i j hij).1
  letI : Module.Free (Polynomial K) Γ(X, W) :=
    (whole_chart_finite_free K g i j hij).2
  letI : IsScalarTower K (Polynomial K) Γ(X,W) :=
    chartPolynomialScalar_original_tower K sX g hg i j hij
  obtain ⟨hn,L,hL⟩ := exists_actualChart_principalTraceEquiv
    K sX ω hω g hg i j hij b hsep
  let e := originalAffineDifferentialCoordinate sX ω hω W hW
  let ell := MatrixDifferentialTrace.frameTraceFunctional K Γ(X,W) b e
  have hm : ∀ c : Γ(X,W), ell (h*c) = Algebra.trace (Polynomial K) Γ(X,W) c := by
    intro c
    exact MatrixDifferentialTrace.frameTraceFunctional_multiple K Γ(X,W) b e c
  refine ⟨L,?_⟩
  intro a c
  have he : ell (a*c) = L a c := by
    apply IsFractionRing.injective (Polynomial K) (P1Proj K).functionField
    exact (traceFunctional_fieldFormula_of_multiple (Polynomial K) Γ(X,W)
      (P1Proj K).functionField X.functionField b ell h hn hm a c).trans (hL a c).symm
  exact (actualChart_frameTraceFunctional_apply K sX ω hω g hg i j hij b (a*c)).symm.trans he

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualChart_regularTraceAdjoint
