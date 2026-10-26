import RequestProject.Vasiu.ProjectiveChartPolynomialAlgebra
import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import RequestProject.Vasiu.EtalePolynomialDifferentialGenerator
import Mathlib.RingTheory.RingHom.Etale

/-! Every ORIGINAL polynomial-chart differential section is p(x) dx in its
literal coordinate. Polynomial coefficients and the differential generator
are produced, not hypotheses. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def chartDifferentialGenerator (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    Γ((p1Struct K).kaehler,Proj.basicOpen (P1Grading K) (Xc i)) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  letI := (p1Struct K).sectionsAlgebra U
  exact affineKaehlerSectionsEquiv (p1Struct K) U
    (Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos)
      (KaehlerDifferential.D K Γ(P1Proj K,U)
        (chartPolynomialRingEquiv K i j hij Polynomial.X))

theorem exists_chartDifferential_polynomialCoefficient (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j)
    (s : Γ((p1Struct K).kaehler,Proj.basicOpen (P1Grading K) (Xc i))) :
    ∃ p : Polynomial K,
      s = chartPolynomialRingEquiv K i j hij p • chartDifferentialGenerator K i j hij := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ (Xc_mem i) one_pos
  letI := (p1Struct K).sectionsAlgebra U
  let e := chartPolynomialAlgEquiv K i j hij
  letI : Algebra (Polynomial K) Γ(P1Proj K,U) := e.toRingHom.toAlgebra
  letI : IsScalarTower K (Polynomial K) Γ(P1Proj K,U) :=
    IsScalarTower.of_algebraMap_eq fun k => (e.commutes k).symm
  letI : Algebra.Etale (Polynomial K) Γ(P1Proj K,U) :=
    (RingHom.Etale.of_bijective e.bijective).toAlgebra
  let ω := (affineKaehlerSectionsEquiv (p1Struct K) U hU).symm s
  obtain ⟨p,hp⟩ := (chartPolynomialRingEquiv K i j hij).surjective
    (etalePolynomialDifferentialEquiv K Γ(P1Proj K,U) ω)
  refine ⟨p, ?_⟩
  apply (affineKaehlerSectionsEquiv (p1Struct K) U hU).symm.injective
  rw [map_smul]
  change ω = chartPolynomialRingEquiv K i j hij p •
    (affineKaehlerSectionsEquiv (p1Struct K) U hU).symm
      (affineKaehlerSectionsEquiv (p1Struct K) U hU
        (KaehlerDifferential.D K Γ(P1Proj K,U)
          (chartPolynomialRingEquiv K i j hij Polynomial.X)))
  rw [LinearEquiv.symm_apply_apply, hp]
  exact etalePolynomialDifferential_eq_coefficient_smul K Γ(P1Proj K,U) ω

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.exists_chartDifferential_polynomialCoefficient
