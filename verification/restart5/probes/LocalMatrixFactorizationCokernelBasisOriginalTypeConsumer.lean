import RequestProject.Reuse.LocalMatrixFactorizationCokernelBasis
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A] (E : A)
      (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (n : ℕ)
      (Φ Ψ : Matrix (Fin n) (Fin n) A),
      Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ r : ℕ, r ≤ n ∧ Nonempty
        (matrixBlockCokernel A (Fin n) Φ ≃ₗ[A] (Fin r → A ⧸ Ideal.span {E})) :=
  localMatrixFactorization_exists_cokernelCoordinates

example :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A] (E : A)
      (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (n : ℕ)
      (Φ Ψ : Matrix (Fin n) (Fin n) A),
      Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ ht : Module.IsTorsionBy A (matrixBlockCokernel A (Fin n) Φ) E,
        letI := ht.module
        ∃ r : ℕ, r ≤ n ∧
          Nonempty (Module.Basis (Fin r) (A ⧸ Ideal.span {E})
            (matrixBlockCokernel A (Fin n) Φ)) ∧
          Module.Finite (A ⧸ Ideal.span {E}) (matrixBlockCokernel A (Fin n) Φ) ∧
          Module.Free (A ⧸ Ideal.span {E}) (matrixBlockCokernel A (Fin n) Φ) :=
  localMatrixFactorization_exists_nativeResidueBasis

end VasiuICM
