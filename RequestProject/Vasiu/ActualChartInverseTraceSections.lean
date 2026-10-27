import RequestProject.Vasiu.ActualChartInverseTraceAdjoint
import RequestProject.Vasiu.ChartDifferentialPolynomialCoefficient

/-! The SAME produced inverse-adjoint function satisfies the literal ORIGINAL
 target differential section formula, not merely a generic-field equality. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM.ProjectiveLine

 theorem chartDifferentialPolynomialCoefficient_reconstruct (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j)
    (s : Γ((p1Struct K).kaehler,Proj.basicOpen (P1Grading K) (Xc i))) :
    s = chartPolynomialRingEquiv K i j hij
      (chartDifferentialPolynomialCoefficient K i j hij s) •
        chartDifferentialGenerator K i j hij := by
  obtain ⟨p,hp⟩ := exists_chartDifferential_polynomialCoefficient K i j hij s
  rw [hp, chartDifferentialPolynomialCoefficient_form]

 theorem exists_actualChart_inverseTraceSections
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
    ∀ p : ι → Polynomial K,
    ∃ f : Γ(X,W), ∀ c : Γ(X,W),
      actualChartDifferentialTraceSections K sX g hg i j hij b
        ((f*c) • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
        chartPolynomialRingEquiv K i j hij (∑ k, p k * b.repr c k) •
          chartDifferentialGenerator K i j hij := by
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
  intro p
  obtain ⟨f,hf⟩ := exists_actualChart_inverseTraceAdjoint K sX ω hω g hg i j hij b hsep p
  refine ⟨f,?_⟩
  intro c
  rw [chartDifferentialPolynomialCoefficient_reconstruct K i j hij
    (actualChartDifferentialTraceSections K sX g hg i j hij b
      ((f*c) • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω))]
  rw [chartDifferentialPolynomialCoefficient_actualTrace, hf,
    map_smul, KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
  simp only [smul_eq_mul, mul_one]

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualChart_inverseTraceSections
