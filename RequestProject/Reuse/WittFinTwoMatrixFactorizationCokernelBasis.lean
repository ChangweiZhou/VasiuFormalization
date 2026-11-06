import RequestProject.Reuse.LocalMatrixFactorizationCokernelBasis
import RequestProject.Reuse.WittFinTwoRelationNotSquare

/-! UNCOMPILED actual full Witt power-series specialization. No assumption of
cokernel freeness or of E outside the maximal-ideal square is supplied. -/
noncomputable section
namespace VasiuICM
universe uK

theorem wittFinTwoMatrixFactorization_exists_nativeResidueBasis :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p],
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
          Module.Free (S ⧸ Ideal.span {E}) (matrixBlockCokernel S (Fin n) Φ) := by
  intro p _ k _ _ _ S E n Φ Ψ hp hp'
  exact localMatrixFactorization_exists_nativeResidueBasis S E
    (wittFinTwoRelation_not_mem_maximalIdeal_sq p k) n Φ Ψ hp hp'

end VasiuICM
#print axioms VasiuICM.wittFinTwoMatrixFactorization_exists_nativeResidueBasis
