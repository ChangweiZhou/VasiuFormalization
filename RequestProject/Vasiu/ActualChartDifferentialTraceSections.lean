import RequestProject.Vasiu.ActualChartDifferentialTrace
import RequestProject.Vasiu.ProjectiveChartPolynomialAlgebra
import RequestProject.Vasiu.LinearMapOverSurjectiveScalars

/-! Regular whole-chart trace into the ORIGINAL target differential sheaf
sections, linear over the ORIGINAL target section ring via g.app. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def actualChartDifferentialTraceSections
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,g ⁻¹ᵁ U) :=
      Module.compHom _ (g.app U).hom
    Γ(sX.kaehler,g ⁻¹ᵁ U) →ₗ[Γ(P1Proj K,U)] Γ((p1Struct K).kaehler,U) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let W := g ⁻¹ᵁ U
  letI := (p1Struct K).sectionsAlgebra U
  letI := sX.sectionsAlgebra W
  letI : Algebra (Polynomial K) Γ(P1Proj K,U) :=
    (chartPolynomialAlgEquiv K i j hij).toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun a => (chartPolynomialAlgEquiv K i j hij).commutes a |>.symm
  letI := (chartPolynomialScalar K g i j hij).toAlgebra
  letI : Module (Polynomial K) Γ(sX.kaehler,W) :=
    Module.compHom _ (chartPolynomialScalar K g i j hij)
  letI : Module Γ(P1Proj K,U) Γ(sX.kaehler,W) :=
    Module.compHom _ (g.app U).hom
  letI : IsScalarTower (Polynomial K) Γ(P1Proj K,U) Γ(sX.kaehler,W) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (Polynomial K) Γ((p1Struct K).kaehler,U) :=
    Module.compHom _ (chartPolynomialAlgEquiv K i j hij).toRingHom
  letI : IsScalarTower (Polynomial K) Γ(P1Proj K,U) Γ((p1Struct K).kaehler,U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl

  let hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos
  let L : Γ(sX.kaehler,W) →ₗ[Polynomial K] Γ((p1Struct K).kaehler,U) :=
    ((affineKaehlerSectionsEquiv (p1Struct K) U hU).toLinearMap.restrictScalars (Polynomial K)).comp
      ((KaehlerDifferential.map K K (Polynomial K) Γ(P1Proj K,U)).comp
        (actualChartDifferentialTrace K sX g hg i j hij b))
  exact linearMapOverSurjectiveScalars
    (chartPolynomialAlgEquiv K i j hij).surjective L

theorem actualChartDifferentialTraceSections_apply
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    letI := (p1Struct K).sectionsAlgebra U
    letI : Algebra (Polynomial K) Γ(P1Proj K,U) :=
      (chartPolynomialAlgEquiv K i j hij).toRingHom.toAlgebra
    letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
      IsScalarTower.of_algebraMap_eq fun a => (chartPolynomialAlgEquiv K i j hij).commutes a |>.symm
    ∀ s : Γ(sX.kaehler,g ⁻¹ᵁ U),
      actualChartDifferentialTraceSections K sX g hg i j hij b s =
        affineKaehlerSectionsEquiv (p1Struct K) U
          (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos)
          (KaehlerDifferential.map K K (Polynomial K) Γ(P1Proj K,U)
            (actualChartDifferentialTrace K sX g hg i j hij b s)) := by
  intros
  rfl

end VasiuICM.ProjectiveLine


#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTraceSections
#print axioms VasiuICM.ProjectiveLine.actualChartDifferentialTraceSections_apply
