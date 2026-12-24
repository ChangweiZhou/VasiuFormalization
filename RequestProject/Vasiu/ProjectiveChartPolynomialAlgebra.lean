import RequestProject.Vasiu.OriginalChartScalarTower

/-! The actual polynomial chart equivalence preserves the original structural
K action on target sections, not a transported replacement action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def chartPolynomialAlgEquiv (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    letI := (p1Struct K).sectionsAlgebra (Proj.basicOpen (P1Grading K) (Xc i))
    Polynomial K ≃ₐ[K] Γ(P1Proj K, Proj.basicOpen (P1Grading K) (Xc i)) := by
  letI := (p1Struct K).sectionsAlgebra (Proj.basicOpen (P1Grading K) (Xc i))
  refine (AlgEquiv.ofCommutes (chartPolynomialRingEquiv K i j hij) (?_))
  intro k
  have hc : (chartEquiv (R := K) i j hij).symm (Polynomial.C k) = cst (R := K) (Xc i) k := by
    apply (chartEquiv (R := K) i j hij).injective
    rw [RingEquiv.apply_symm_apply, chartEquiv_cst]
  change Proj.awayToSection (P1Grading K) (Xc i)
      ((chartEquiv (R := K) i j hij).symm (Polynomial.C k)) =
    structuralSectionMap K (p1Struct K) (Proj.basicOpen (P1Grading K) (Xc i)) k
  rw [hc]
  exact ConcreteCategory.congr_hom (chart_constant_structure K i) k

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chartPolynomialAlgEquiv
