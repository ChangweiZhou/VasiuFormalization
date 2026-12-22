import RequestProject.Vasiu.SmoothCurveAffineNormal
import RequestProject.Vasiu.ActualChartFunctionFieldBasis
import Mathlib.RingTheory.DedekindDomain.Basic

/-! Source-only: the WHOLE actual finite chart algebra is Dedekind and is the
integral closure of the literal polynomial chart in the SAME original function
field. No monogenic model, branch localization, or normality input. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.ProjectiveLine

theorem actualChart_dedekind_integralClosure
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (i j : Fin 2) (hij : i ≠ j) :
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI := nonempty_chart_preimage K g i j hij
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI : Algebra (Polynomial K) X.functionField :=
      ((X.germToFunctionField W).hom.comp (chartPolynomialScalar K g i j hij)).toAlgebra
    IsDedekindDomain Γ(X, W) ∧
      IsIntegralClosure Γ(X, W) (Polynomial K) X.functionField := by
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
  letI : Nonempty W := nonempty_chart_preimage K g i j hij
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : Algebra (Polynomial K) X.functionField :=
    ((X.germToFunctionField W).hom.comp (chartPolynomialScalar K g i j hij)).toAlgebra
  letI : IsScalarTower (Polynomial K) Γ(X, W) X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  letI : IsFractionRing Γ(X, W) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X W hW
  letI : IsIntegrallyClosed Γ(X, W) :=
    RationalExtension.integrallyClosed_affineSections_of_smoothCurve K f W hW
  letI : Module.Finite (Polynomial K) Γ(X, W) :=
    (whole_chart_finite_free K g i j hij).1
  letI : Algebra.IsIntegral (Polynomial K) Γ(X, W) := inferInstance
  letI : IsIntegralClosure Γ(X, W) (Polynomial K) X.functionField :=
    IsIntegralClosure.of_isIntegrallyClosed Γ(X, W) (Polynomial K) X.functionField
  -- Mathlib v4.31: `DimensionLEOne.isIntegralClosure` became `of_isIntegral`.
  haveI : Algebra.IsIntegral (Polynomial K) Γ(X, W) :=
    IsIntegralClosure.isIntegral_algebra (Polynomial K) X.functionField
  letI : Ring.DimensionLEOne Γ(X, W) :=
    Ring.DimensionLEOne.of_isIntegral (R := Polynomial K) Γ(X, W)
  letI : IsNoetherianRing Γ(X, W) :=
    IsNoetherianRing.of_finite (Polynomial K) Γ(X, W)
  have hD : IsDedekindDomain Γ(X, W) :=
    { (inferInstance : IsDomain Γ(X, W)), ‹IsNoetherianRing Γ(X, W)›,
      ‹Ring.DimensionLEOne Γ(X, W)›, ‹IsIntegrallyClosed Γ(X, W)› with }
  exact ⟨hD, inferInstance⟩

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.actualChart_dedekind_integralClosure
