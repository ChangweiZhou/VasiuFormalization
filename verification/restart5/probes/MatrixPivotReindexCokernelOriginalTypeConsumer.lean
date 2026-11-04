import RequestProject.Reuse.MatrixPivotReindexCokernel
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (n : ℕ) (E : A)
      (Φ Ψ : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
      (i j : Fin (n + 1)),
      IsUnit (Φ i j) → Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ eRow eCol : PUnit ⊕ Fin n ≃ Fin (n + 1),
        eRow (Sum.inl PUnit.unit) = i ∧ eCol (Sum.inl PUnit.unit) = j ∧
        (∀ a : Fin n, eRow (Sum.inr a) = i.succAbove a) ∧
        (∀ a : Fin n, eCol (Sum.inr a) = j.succAbove a) ∧
        let Φ₀ := Φ.submatrix eRow eCol
        let Ψ₀ := Ψ.submatrix eCol eRow
        IsUnit (Φ₀ (Sum.inl PUnit.unit) (Sum.inl PUnit.unit)) ∧
        Φ₀ * Ψ₀ = E • 1 ∧ Ψ₀ * Φ₀ = E • 1 ∧
        ∃ C : ((Fin (n + 1) → A) ⧸ LinearMap.range Φ.mulVecLin) ≃ₗ[A]
            (((PUnit ⊕ Fin n) → A) ⧸ LinearMap.range Φ₀.mulVecLin),
          ∀ x : Fin (n + 1) → A, C (Submodule.Quotient.mk x) =
            Submodule.Quotient.mk (fun a => x (eRow a)) :=
  matrixPivotReindex_exists_cokernelEquiv
end VasiuICM

example (A : Type*) [CommRing A] (n : ℕ)
    (Ψ : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (eRow eCol : PUnit ⊕ Fin n ≃ Fin (n + 1)) :
    ∃ C : ((Fin (n + 1) → A) ⧸ LinearMap.range Ψ.mulVecLin) ≃ₗ[A]
        (((PUnit ⊕ Fin n) → A) ⧸ LinearMap.range (Ψ.submatrix eCol eRow).mulVecLin),
      ∀ x : Fin (n + 1) → A, C (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (fun a => x (eCol a)) :=
  VasiuICM.matrixPivotReindex_exists_companionCokernelEquiv A n Ψ eRow eCol
