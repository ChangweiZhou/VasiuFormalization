import RequestProject.Vasiu.PrincipalDifferentActualFieldsNonzero
import RequestProject.Vasiu.ActualChartOriginalNoetherCoefficient
import RequestProject.Vasiu.NoetherImageNativeDifferent
import RequestProject.Vasiu.ActualChartDedekindClosure
import RequestProject.Vasiu.DominantFunctionFieldFinite

/-! Whole-chart ordinary trace duality with the SAME original differential frame.
The principal different and its nonzero generator are derived. This does not yet
identify this adjoint with the literal differential sheaf trace pairing. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

 theorem exists_actualChart_principalTraceEquiv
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
    let h := actualChartOriginalDifferentialCoefficient K sX ω hω g i j hij
    h ≠ 0 ∧ ∃ L : Γ(X, W) ≃ₗ[Polynomial K] (Γ(X, W) →ₗ[Polynomial K] Polynomial K),
      ∀ a c : Γ(X, W),
        algebraMap (Polynomial K) (P1Proj K).functionField (L a c) =
          Algebra.trace (P1Proj K).functionField X.functionField
            ((algebraMap Γ(X, W) X.functionField a /
              algebraMap Γ(X, W) X.functionField h) *
                algebraMap Γ(X, W) X.functionField c) := by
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
  have hDC := actualChart_dedekind_integralClosure K sX g i j hij
  letI : IsDedekindDomain Γ(X, W) := hDC.1
  letI : IsIntegralClosure Γ(X, W) (Polynomial K) X.functionField := hDC.2
  have hd : differentIdeal (Polynomial K) Γ(X, W) = Ideal.span {h} :=
    (noetherDiagonalImage_eq_nativeDifferent (Polynomial K) Γ(X, W)
      (P1Proj K).functionField X.functionField b).symm.trans
        (actualChart_noether_eq_originalDifferentialCoefficient K sX ω hω g hg i j hij)
  have hn : h ≠ 0 := principalDifferent_generator_ne_zero_actualFields
    (Polynomial K) Γ(X, W) (P1Proj K).functionField X.functionField h hd
  refine ⟨hn, principalDifferentTraceEquiv (Polynomial K) Γ(X, W)
    (P1Proj K).functionField X.functionField h hd b hn, ?_⟩
  intro a c
  exact principalDifferentTraceEquiv_apply (Polynomial K) Γ(X, W)
    (P1Proj K).functionField X.functionField h hd b hn a c

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_actualChart_principalTraceEquiv
