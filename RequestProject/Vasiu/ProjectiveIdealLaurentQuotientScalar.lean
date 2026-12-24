import RequestProject.Vasiu.ProjectiveIdealLaurentQuotientSections
import RequestProject.Vasiu.PolynomialProjectiveOverlapStructuralScalar

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

/-- Actual restricted constants equal the ORIGINAL closed-subscheme
structural sectionsAlgebra constants. -/
theorem projectiveIdealLaurent_structural_constants
    (J : Finset (Fin N)) (hJ : J.Nonempty) :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
    ∀ r : R, (I.subschemeι.app (projectiveLaurentAffineOpen N R J hJ).1).hom
        (polynomialProjectiveOverlapConstants N J R r) = algebraMap R _ r := by
  let U := (projectiveLaurentAffineOpen N R J hJ).1
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ U)
  intro r
  have hcomp : (polynomialProjectiveStructure N R).appLE ⊤ U (by simp) ≫ I.subschemeι.app U =
      (I.subschemeι ≫ polynomialProjectiveStructure N R).appLE ⊤
        (I.subschemeι ⁻¹ᵁ U) (by simp) := by
    rw [I.subschemeι.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  have hmaps := congrArg (fun f => f ≫ I.subschemeι.app U)
    (polynomialProjectiveOverlap_constant_structure N J R hJ)
  try dsimp only at hmaps
  simp only [Category.assoc] at hmaps
  rw [hcomp] at hmaps
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmaps) r

/-- The canonical actual Γ-to-quotient comparison preserves independently
specified original structural scalars, not an action transported by the
ring equivalence. -/
def projectiveIdealLaurentQuotientSectionsAlgEquiv
    (J : Finset (Fin N)) (hJ : J.Nonempty) :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
    Γ(I.subscheme,I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1) ≃ₐ[R]
      ProjectiveIdealLaurentQuotient N R I J hJ := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
  refine (AlgEquiv.ofCommutes (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ) (?_))
  intro r
  exact (congrArg (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ)
    (projectiveIdealLaurent_structural_constants N R I J hJ r).symm).trans
      ((projectiveIdealLaurentQuotientSectionsEquiv_app N R I J hJ
        (polynomialProjectiveOverlapConstants N J R r)).trans
          (congrArg (Ideal.Quotient.mk _)
            (polynomialProjectiveOverlapLaurentEquiv_constants N J R hJ r)))

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurent_structural_constants
#print axioms VasiuICM.projectiveIdealLaurentQuotientSectionsAlgEquiv
