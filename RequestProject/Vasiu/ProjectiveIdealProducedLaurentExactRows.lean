import RequestProject.Vasiu.ProjectiveIdealLaurentAugmentationExact

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Original-input producer of the actual first exact row on every nonempty
standard overlap. One finite homogeneous family is shared by all rows. -/
theorem projectiveIdeal_exists_finite_actual_laurent_exact_rows
    (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a)),
      ∀ (J : Finset (Fin N)) (hJ : J.Nonempty),
        letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
          (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
        LinearMap.range (partialLaurentAugmentationDegreeMap N J R
          (fun a => (d a : ℤ)) F (fun a => hF a) 0) =
            LinearMap.ker (projectiveIdealLaurentToSections N R I J hJ) ∧
        Function.Surjective (projectiveIdealLaurentToSections N R I J hJ) := by
  obtain ⟨κ,hκ,d,F,hF,hgen,himage⟩ :=
    projectiveIdeal_exists_finite_laurent_augmentation_presentations N R I
  letI : Fintype κ := hκ
  refine ⟨κ,hκ,d,F,hF,?_⟩
  intro J hJ
  letI := (I.subschemeι ≫ polynomialProjectiveStructure N R).sectionsAlgebra
    (I.subschemeι ⁻¹ᵁ (projectiveLaurentAffineOpen N R J hJ).1)
  exact ⟨projectiveIdealLaurentToSections_range_eq_ker N R I d F hF J hJ (himage J hJ),
    projectiveIdealLaurentToSections_surjective N R I J hJ⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_finite_actual_laurent_exact_rows
