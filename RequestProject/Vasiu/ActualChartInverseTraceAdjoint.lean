import RequestProject.Vasiu.ActualChartRegularTraceAdjoint

/-! Actual inverse adjoint for prescribed polynomial dual coordinates on the
SAME whole-chart basis. The scalar section f is produced, not assumed. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM.ProjectiveLine
 theorem exists_actualChart_inverseTraceAdjoint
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
      actualChartDifferentialTrace K sX g hg i j hij b
        ((f*c) • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) =
        (∑ k, p k * b.repr c k) • KaehlerDifferential.D K (Polynomial K) Polynomial.X := by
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
  obtain ⟨L,hL⟩ := exists_actualChart_regularTraceAdjoint K sX ω hω g hg i j hij b hsep
  let ell : Γ(X,W) →ₗ[Polynomial K] Polynomial K := b.constr (Polynomial K) p
  refine ⟨L.symm ell,?_⟩
  intro c
  apply (KaehlerDifferential.polynomialEquiv K).injective
  rw [hL, L.apply_symm_apply, map_smul,
    KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
  change ell c = (∑ k, p k * b.repr c k) * 1
  rw [mul_one]
  change (b.constr (Polynomial K) p) c = _
  rw [b.constr_apply_fintype (Polynomial K) p c]
  apply Finset.sum_congr rfl
  intro k hk
  change b.repr c k * p k = p k * b.repr c k
  exact mul_comm _ _

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualChart_inverseTraceAdjoint
