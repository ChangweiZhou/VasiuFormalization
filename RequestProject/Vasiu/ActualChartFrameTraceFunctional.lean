import RequestProject.Vasiu.MatrixFrameTraceFunctional
import RequestProject.Vasiu.ActualChartOriginalNoetherCoefficient
import RequestProject.Vasiu.ActualChartDifferentialTrace

/-! The matrix functional uses exactly the original global ω restriction. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine
 theorem actualChart_frameTraceFunctional_apply
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K))
    (ω : Γ(sX.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI := sX.sectionsAlgebra W
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := chartPolynomialScalar_original_tower K sX g hg i j hij
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
    ∀ a : Γ(X,W),
      MatrixDifferentialTrace.frameTraceFunctional K Γ(X,W) b
        (originalAffineDifferentialCoordinate sX ω hω W hW) a =
      KaehlerDifferential.polynomialEquiv K
        (actualChartDifferentialTrace K sX g hg i j hij b
          (a • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)) := by
  let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
  letI := sX.sectionsAlgebra W
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := chartPolynomialScalar_original_tower K sX g hg i j hij
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  dsimp only
  intro a
  let e := originalAffineDifferentialCoordinate sX ω hω W hW
  have he : e.symm a = (affineKaehlerSectionsEquiv sX W hW).symm
      (a • sX.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) := by
    calc
      e.symm a = a • e.symm 1 := by
        simpa only [smul_eq_mul, mul_one] using! e.symm.map_smul a (1 : Γ(X,W))
      _ = _ := by
        rw [show e.symm 1 = _ from originalAffineDifferentialCoordinate_symm_one sX ω hω W hW]
        exact ((affineKaehlerSectionsEquiv sX W hW).symm.map_smul a _).symm
  change KaehlerDifferential.polynomialEquiv K
      (MatrixDifferentialTrace.differentialTrace K b (e.symm a)) = _
  rw [he]
  rfl
end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.actualChart_frameTraceFunctional_apply
