import RequestProject.Reuse.LocalMatrixFactorizationUnitRow
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A]
      (ι : Type*) [Fintype ι] [DecidableEq ι]
      (E : A) (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2)
      (Φ Ψ : Matrix ι ι A),
      Φ * Ψ = E • (1 : Matrix ι ι A) →
      ∀ i : ι, ∃ j : ι, IsUnit (Φ i j) ∨ IsUnit (Ψ j i) :=
  localMatrixFactorization_exists_unit_in_row
end VasiuICM
