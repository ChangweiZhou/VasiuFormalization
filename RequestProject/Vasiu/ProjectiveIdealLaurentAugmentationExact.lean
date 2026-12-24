import RequestProject.Vasiu.ProjectiveIdealLaurentQuotientScalar
import RequestProject.Vasiu.ProjectiveIdealProducedLaurentAugmentation

-- Mathlib Dec 2026: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

/-- Actual R-linear closed-subscheme section map, retaining the original
structural action rather than replacing its codomain by an arbitrary quotient. -/
def projectiveIdealLaurentToSections (J : Finset (Fin N)) (hJ : J.Nonempty) :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
    partialLaurentWeightComponent N J R 0 →ₗ[R]
      Γ(I.subscheme,I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
  exact (projectiveIdealLaurentQuotientSectionsAlgEquiv N R I J hJ).symm.toLinearMap.comp
    (Ideal.Quotient.mkₐ R (projectiveIdealLaurentOverlap N J R I hJ)).toLinearMap

theorem projectiveIdealLaurentToSections_surjective (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Function.Surjective (projectiveIdealLaurentToSections N R I J hJ) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
  exact (projectiveIdealLaurentQuotientSectionsAlgEquiv N R I J hJ).symm.surjective.comp
    (Ideal.Quotient.mk_surjective)

theorem projectiveIdealLaurentToSections_app (J : Finset (Fin N)) (hJ : J.Nonempty)
    (s : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin N) R),(projectiveLaurentAffineOpen N R J hJ).1)) :
    projectiveIdealLaurentToSections N R I J hJ
      (polynomialProjectiveOverlapLaurentEquiv N J R hJ s) =
        (I.subschemeι.app (projectiveLaurentAffineOpen N R J hJ).1).hom s := by
  apply (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ).injective
  change (projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ)
      ((projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ).symm
        (Ideal.Quotient.mk _ (polynomialProjectiveOverlapLaurentEquiv N J R hJ s))) = _
  rw [RingEquiv.apply_symm_apply]
  exact (projectiveIdealLaurentQuotientSectionsEquiv_app N R I J hJ s).symm

theorem projectiveIdealLaurentToSections_eq_zero_iff (J : Finset (Fin N)) (hJ : J.Nonempty)
    (y : partialLaurentWeightComponent N J R 0) :
    projectiveIdealLaurentToSections N R I J hJ y = 0 ↔
      y ∈ projectiveIdealLaurentOverlap N J R I hJ := by
  let E := projectiveIdealLaurentQuotientSectionsEquiv N R I J hJ
  change E.symm (Ideal.Quotient.mk _ y) = 0 ↔ _
  constructor
  · intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (E.symm.injective (h.trans (map_zero E.symm).symm))
  · intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,map_zero]

/-- Exact first localized graded-presentation row for actual closed-scheme
sections, with its original R-module structure. -/
theorem projectiveIdealLaurentToSections_range_eq_ker
    {κ : Type v} [Fintype κ] (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
    (hF : ∀ a, (F a).IsHomogeneous (d a))
    (J : Finset (Fin N)) (hJ : J.Nonempty)
    (himage : ∀ y : partialLaurentWeightComponent N J R 0,
      y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
        y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
          (fun a => (d a : ℤ)) F (fun a => hF a) 0)) :
    letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
      (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
    LinearMap.range (partialLaurentAugmentationDegreeMap N J R
      (fun a => (d a : ℤ)) F (fun a => hF a) 0) =
      LinearMap.ker (projectiveIdealLaurentToSections N R I J hJ) := by
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
  ext y
  exact (himage y).symm.trans (projectiveIdealLaurentToSections_eq_zero_iff N R I J hJ y).symm

end VasiuICM
#print axioms VasiuICM.projectiveIdealLaurentToSections_surjective
#print axioms VasiuICM.projectiveIdealLaurentToSections_app
#print axioms VasiuICM.projectiveIdealLaurentToSections_eq_zero_iff
#print axioms VasiuICM.projectiveIdealLaurentToSections_range_eq_ker
