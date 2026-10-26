import RequestProject.Vasiu.OriginalChartScalarTower
import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import RequestProject.Vasiu.MatrixDifferentialTrace

/-! Regular differential trace on the WHOLE affine preimage of an actual
projective-line chart, applied to the ORIGINAL differential sheaf. The supplied
basis is of the whole chart algebra. No generic comparison or gluing premise. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def actualChartDifferentialTrace
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    letI : Module (Polynomial K) Γ(sX.kaehler, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) :=
      Module.compHom _ (chartPolynomialScalar K g i j hij)
    Γ(sX.kaehler, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) →ₗ[Polynomial K]
      KaehlerDifferential K (Polynomial K) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  letI := sX.sectionsAlgebra W
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(X, W) :=
    chartPolynomialScalar_original_tower K sX g hg i j hij
  letI : Module (Polynomial K) Γ(sX.kaehler, W) :=
    Module.compHom _ (chartPolynomialScalar K g i j hij)
  letI : IsScalarTower (Polynomial K) Γ(X, W) Γ(sX.kaehler, W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  exact (MatrixDifferentialTrace.differentialTrace K b).comp
    ((affineKaehlerSectionsEquiv sX W hW).symm.toLinearMap.restrictScalars (Polynomial K))

theorem actualChartDifferentialTrace_on_affineKaehler
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)
    letI := sX.sectionsAlgebra W
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    letI := chartPolynomialScalar_original_tower K sX g hg i j hij
    ∀ ω : KaehlerDifferential K Γ(X, W),
      actualChartDifferentialTrace K sX g hg i j hij b
        (affineKaehlerSectionsEquiv sX W
          ((Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g) ω) =
        MatrixDifferentialTrace.differentialTrace K b ω := by
  intro W
  letI := sX.sectionsAlgebra W
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI := chartPolynomialScalar_original_tower K sX g hg i j hij
  intro ω
  have hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g
  change MatrixDifferentialTrace.differentialTrace K b
    ((affineKaehlerSectionsEquiv sX W hW).symm ((affineKaehlerSectionsEquiv sX W hW) ω)) = _
  rw [LinearEquiv.symm_apply_apply]

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTrace
#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTrace_on_affineKaehler
