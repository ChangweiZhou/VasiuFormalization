import RequestProject.Vasiu.ProjectiveChartDifferentialGenerator
import RequestProject.Vasiu.ActualChartDifferentialTraceSections

/-! A literal polynomial coefficient on original chart differential sections.
It recovers p from p dx and identifies the regular actual trace coefficient;
no existential polynomial or comparison hypothesis is hidden. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def chartDifferentialPolynomialCoefficient (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j)
    (s : Γ((p1Struct K).kaehler,Proj.basicOpen (P1Grading K) (Xc i))) : Polynomial K := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI := (p1Struct K).sectionsAlgebra U
  let e := chartPolynomialAlgEquiv K i j hij
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,U) :=
    (RingHom.Etale.of_bijective e.bijective).toAlgebra
  exact e.symm (etalePolynomialDifferentialEquiv K Γ(P1Proj K,U)
    ((affineKaehlerSectionsEquiv (p1Struct K) U hU).symm s))

theorem chartDifferentialPolynomialCoefficient_form (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (p : Polynomial K) :
    chartDifferentialPolynomialCoefficient K i j hij
      (chartPolynomialRingEquiv K i j hij p • chartDifferentialGenerator K i j hij) = p := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI := (p1Struct K).sectionsAlgebra U
  let e := chartPolynomialAlgEquiv K i j hij
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,U) :=
    (RingHom.Etale.of_bijective e.bijective).toAlgebra
  change e.symm (etalePolynomialDifferentialEquiv K Γ(P1Proj K,U)
    ((affineKaehlerSectionsEquiv (p1Struct K) U hU).symm
      (e p • affineKaehlerSectionsEquiv (p1Struct K) U hU
        (KaehlerDifferential.D K Γ(P1Proj K,U) (algebraMap (Polynomial K) Γ(P1Proj K,U) Polynomial.X))))) = p
  rw [map_smul, LinearEquiv.symm_apply_apply, map_smul,
    etalePolynomialDifferentialEquiv_D_X, smul_eq_mul, mul_one,
    AlgEquiv.symm_apply_apply]

theorem chartDifferentialPolynomialCoefficient_actualTrace
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsFinite g]
    (hg : g ≫ p1Struct K = sX) (i j : Fin 2) (hij : i ≠ j)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (eB : letI := (chartPolynomialScalar K g i j hij).toAlgebra
      Module.Basis ι (Polynomial K) Γ(X,g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)))
    (s : Γ(sX.kaehler,g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))) :
    chartDifferentialPolynomialCoefficient K i j hij
      (actualChartDifferentialTraceSections K sX g hg i j hij eB s) =
    KaehlerDifferential.polynomialEquiv K
      (actualChartDifferentialTrace K sX g hg i j hij eB s) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI := (p1Struct K).sectionsAlgebra U
  let e := chartPolynomialAlgEquiv K i j hij
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,U) :=
    (RingHom.Etale.of_bijective e.bijective).toAlgebra
  rw [actualChartDifferentialTraceSections_apply]
  change e.symm (etalePolynomialDifferentialEquiv K Γ(P1Proj K,U)
    ((affineKaehlerSectionsEquiv (p1Struct K) U hU).symm
      (affineKaehlerSectionsEquiv (p1Struct K) U hU
        (KaehlerDifferential.map K K (Polynomial K) Γ(P1Proj K,U)
          (actualChartDifferentialTrace K sX g hg i j hij eB s))))) = _
  rw [LinearEquiv.symm_apply_apply, etalePolynomialDifferentialEquiv_map]
  exact e.symm_apply_apply _

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chartDifferentialPolynomialCoefficient_form
#print axioms VasiuICM.ProjectiveLine.chartDifferentialPolynomialCoefficient_actualTrace
