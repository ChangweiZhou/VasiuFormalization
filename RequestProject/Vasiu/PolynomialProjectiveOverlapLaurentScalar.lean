import RequestProject.Vasiu.PolynomialProjectiveOverlapLaurentEquiv
import RequestProject.Vasiu.PartialLaurentHomogeneousAwayScalar
import RequestProject.Vasiu.PolynomialProjectiveSpaceStructure

/-! Literal structural scalar compatibility on projective coordinate
overlaps: the chart map to Spec R uses graded constants, and these constants
are respected by the actual section/Laurent comparison. The structural
composite is written explicitly to retain arbitrary coefficient universes
with the finite variable type Fin N. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (J : Finset (Fin N)) (R : Type u) [CommRing R]

theorem polynomialProjectiveOverlap_chart_structure (hJ : J.Nonempty) :
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R)
      (partialLaurentDenominator_homogeneous N J R) (Finset.card_pos.mpr hJ) ≫
        (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin N) R) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin N) R 0)))) =
      Spec.map (CommRingCat.ofHom (partialLaurentHomogeneousAwayConstants N J R)) := by
  rw [← Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp]
  rfl

def polynomialProjectiveOverlapConstants : R →+*
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R)) :=
  (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin N) R)
    (partialLaurentDenominator N J R)).hom.comp (partialLaurentHomogeneousAwayConstants N J R)

theorem polynomialProjectiveOverlapLaurentEquiv_constants (hJ : J.Nonempty) (r : R) :
    polynomialProjectiveOverlapLaurentEquiv N J R hJ (polynomialProjectiveOverlapConstants N J R r) =
      algebraMap R (partialLaurentWeightComponent N J R 0) r := by
  change polynomialProjectiveOverlapLaurentEquiv N J R hJ
    ((Proj.awayToSection _ _) (partialLaurentHomogeneousAwayConstants N J R r)) = _
  rw [polynomialProjectiveOverlapLaurentEquiv_awayToSection]
  exact Subtype.ext (partialLaurentHomogeneousAwayMap_constants N J R r)

def polynomialProjectiveOverlapLaurentAlgEquiv (hJ : J.Nonempty) :
    letI := (polynomialProjectiveOverlapConstants N J R).toAlgebra
    Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R) (partialLaurentDenominator N J R)) ≃ₐ[R]
        partialLaurentWeightComponent N J R 0 := by
  letI := (polynomialProjectiveOverlapConstants N J R).toAlgebra
  exact (AlgEquiv.ofCommutes (polynomialProjectiveOverlapLaurentEquiv N J R hJ) (polynomialProjectiveOverlapLaurentEquiv_constants N J R hJ))

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveOverlap_chart_structure
#print axioms VasiuICM.polynomialProjectiveOverlapLaurentAlgEquiv
