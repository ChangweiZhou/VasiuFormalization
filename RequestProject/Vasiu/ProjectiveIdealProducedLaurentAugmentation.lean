import RequestProject.Vasiu.FiniteCoordinateProjectiveIdealFiniteHomogeneousGenerators
import RequestProject.Vasiu.ProjectiveIdealLaurentAugmentation

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- For the ORIGINAL ideal sheaf, one produced finite homogeneous family
presents every nonempty standard-overlap ideal by the literal degree-zero
Laurent augmentation. No homogeneous presentation or basis is assumed. -/
theorem projectiveIdeal_exists_finite_laurent_augmentation_presentations
    (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℕ) (F : κ → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a)),
      (∀ i, Ideal.span (Set.range (fun a => finitePolynomialChartElement N R (d a) (F a) (hF a) i)) =
        finitePolynomialProjectiveIdealChart N R I i) ∧
      ∀ (J : Finset (Fin N)) (hJ : J.Nonempty) (y : partialLaurentWeightComponent N J R 0),
        y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0) := by
  obtain ⟨κ,hκ,d,F,hF,hgen⟩ :=
    FiniteCoordinate.projectiveIdeal_exists_finite_homogeneous_chart_generators I
  letI : Fintype κ := hκ
  refine ⟨κ,hκ,d,F,hF,hgen,?_⟩
  intro J hJ y
  obtain ⟨i,hi⟩ := hJ
  exact projectiveIdealLaurentOverlap_mem_iff_augmentation_range N J R I d F hF i hi (hgen i) y

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_finite_laurent_augmentation_presentations
