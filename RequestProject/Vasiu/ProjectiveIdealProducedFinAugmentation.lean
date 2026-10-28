import RequestProject.Vasiu.ProjectiveIdealProducedLaurentAugmentation

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The SAME produced homogeneous family is reindexed by an actual Fin
label equivalence. Chart ideals and actual augmentation images are retained,
so the finite matrix/syzygy interface requires no new presentation premise. -/
theorem projectiveIdeal_exists_fin_laurent_augmentation_presentations
    (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (F : Fin m → MvPolynomial (Fin N) R)
      (hF : ∀ a, (F a).IsHomogeneous (d a)),
      (∀ i, Ideal.span (Set.range (fun a => finitePolynomialChartElement N R (d a) (F a) (hF a) i)) =
        finitePolynomialProjectiveIdealChart N R I i) ∧
      ∀ (J : Finset (Fin N)) (hJ : J.Nonempty) (y : partialLaurentWeightComponent N J R 0),
        y ∈ projectiveIdealLaurentOverlap N J R I hJ ↔
          y ∈ LinearMap.range (partialLaurentAugmentationDegreeMap N J R
            (fun a => (d a : ℤ)) F (fun a => hF a) 0) := by
  classical
  obtain ⟨κ,hκ,d,F,hF,hgen,himage⟩ :=
    projectiveIdeal_exists_finite_laurent_augmentation_presentations N R I
  letI : Fintype κ := hκ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hgen' (i : Fin N) :
      Ideal.span (Set.range (fun a : Fin (Fintype.card κ) =>
        finitePolynomialChartElement N R (d (e a)) (F (e a)) (hF (e a)) i)) =
          finitePolynomialProjectiveIdealChart N R I i := by
    have hr := e.surjective.range_comp
      (fun a : κ => finitePolynomialChartElement N R (d a) (F a) (hF a) i)
    change Ideal.span (Set.range ((fun a : κ =>
      finitePolynomialChartElement N R (d a) (F a) (hF a) i) ∘ e)) = _
    rw [hr]
    exact hgen i
  refine ⟨Fintype.card κ,(fun a => d (e a)),(fun a => F (e a)),
    (fun a => hF (e a)),hgen',?_⟩
  intro J hJ y
  obtain ⟨i,hi⟩ := hJ
  exact projectiveIdealLaurentOverlap_mem_iff_augmentation_range N J R I
    (fun a => d (e a)) (fun a => F (e a)) (fun a => hF (e a)) i hi (hgen' i) y

end VasiuICM
#print axioms VasiuICM.projectiveIdeal_exists_fin_laurent_augmentation_presentations
