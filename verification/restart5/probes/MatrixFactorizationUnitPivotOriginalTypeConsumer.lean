import RequestProject.Reuse.MatrixFactorizationUnitPivot
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (n : ℕ) (E : A)
      (Φ Ψ : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A),
      IsUnit (Φ (Sum.inl PUnit.unit) (Sum.inl PUnit.unit)) →
      Φ * Ψ = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) →
      Ψ * Φ = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) →
      ∃ L R Li Ri : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A,
      ∃ Φ₁ Ψ₁ : Matrix (Fin n) (Fin n) A,
        L * Li = 1 ∧ Li * L = 1 ∧ R * Ri = 1 ∧ Ri * R = 1 ∧
        L * Φ * R = Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 Φ₁ ∧
        Ri * Ψ * Li = Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 Ψ₁ ∧
        Φ₁ * Ψ₁ = E • (1 : Matrix (Fin n) (Fin n) A) ∧
        Ψ₁ * Φ₁ = E • (1 : Matrix (Fin n) (Fin n) A) :=
  matrixFactorization_unitPivot_blocks
end VasiuICM
