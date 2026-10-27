import RequestProject.Vasiu.OriginalAffineDifferentialCoordinate
import RequestProject.Vasiu.OriginalChartScalarTower
import RequestProject.Vasiu.PolynomialTensorNoetherIdeal

/-! Source-only: attach the derived global Noether ideal to the WHOLE actual
chart and the SAME original global differential frame. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace VasiuICM.ProjectiveLine

/-- Literal coefficient of d(actual g-coordinate) in the restriction of the
original global frame. No new differential frame is chosen. -/
def actualChartOriginalDifferentialCoefficient
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K))
    (ω : Γ(sX.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] (i j : Fin 2) (hij : i ≠ j) :
    Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
  letI := sX.sectionsAlgebra W
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  exact originalAffineDifferentialCoordinate sX ω hω W hW
    (KaehlerDifferential.D K Γ(X, W) (chartPolynomialScalar K g i j hij Polynomial.X))

/-- The same coefficient reconstructs the actual differential section with
the literal ω restriction on the whole preimage, not a branch localization. -/
theorem actualChartOriginalDifferentialCoefficient_reconstruct
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K))
    (ω : Γ(sX.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] (i j : Fin 2) (hij : i ≠ j) :
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI := sX.sectionsAlgebra W
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
    actualChartOriginalDifferentialCoefficient K sX ω hω g i j hij •
      sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω =
      affineKaehlerSectionsEquiv sX W hW
        (KaehlerDifferential.D K Γ(X, W)
          (chartPolynomialScalar K g i j hij Polynomial.X)) := by
  exact originalAffineDifferentialCoordinate_D_reconstruct sX ω hω _ _ _

/-- All algebraic smoothness, finiteness, original scalar-tower compatibility,
and the differential coordinate are DERIVED from the actual chart data. -/
theorem actualChart_noether_eq_originalDifferentialCoefficient
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (ω : Γ(sX.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j) :
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI := sX.sectionsAlgebra W
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    noetherDiagonalImage
      (Algebra.TensorProduct.lmul' (Polynomial K) :
        Γ(X, W) ⊗[Polynomial K] Γ(X, W) →ₐ[Polynomial K] Γ(X, W)).toRingHom =
      Ideal.span {actualChartOriginalDifferentialCoefficient K sX ω hω g i j hij} := by
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
  letI := sX.sectionsAlgebra W
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(X, W) :=
    chartPolynomialScalar_original_tower K sX g hg i j hij
  letI : Module.Finite (Polynomial K) Γ(X, W) :=
    (whole_chart_finite_free K g i j hij).1
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  letI : SmoothOfRelativeDimension 1 (ActualTensorDiagonal.baseMorphism K Γ(X, W)) :=
    originalAffine_structural_smooth sX W hW
  exact polynomial_tensor_noether_eq_differential_coefficient K Γ(X, W)
    (originalAffineDifferentialCoordinate sX ω hω W hW)

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.actualChartOriginalDifferentialCoefficient_reconstruct
#print axioms VasiuICM.ProjectiveLine.actualChart_noether_eq_originalDifferentialCoefficient
