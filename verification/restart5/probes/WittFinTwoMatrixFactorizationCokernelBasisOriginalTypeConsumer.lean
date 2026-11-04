import RequestProject.Reuse.WittFinTwoMatrixFactorizationCokernelBasis
noncomputable section
namespace VasiuICM
example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    let E : S := (p : S) - MvPowerSeries.X (0 : Fin 2)
    ∀ (n : ℕ) (Φ Ψ : Matrix (Fin n) (Fin n) S),
      Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ ht : Module.IsTorsionBy S (matrixBlockCokernel S (Fin n) Φ) E,
        letI := ht.module
        ∃ r : ℕ, r ≤ n ∧
          Nonempty (Module.Basis (Fin r) (S ⧸ Ideal.span {E})
            (matrixBlockCokernel S (Fin n) Φ)) ∧
          Module.Finite (S ⧸ Ideal.span {E}) (matrixBlockCokernel S (Fin n) Φ) ∧
          Module.Free (S ⧸ Ideal.span {E}) (matrixBlockCokernel S (Fin n) Φ) :=
  wittFinTwoMatrixFactorization_exists_nativeResidueBasis
end VasiuICM
