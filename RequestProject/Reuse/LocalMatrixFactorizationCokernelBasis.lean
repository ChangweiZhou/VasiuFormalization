import RequestProject.Reuse.LocalMatrixFactorizationUnitRow
import RequestProject.Reuse.MatrixFactorizationUnitPivot
import RequestProject.Reuse.MatrixIndependentChangeCokernel
import RequestProject.Reuse.MatrixBlockCokernelSplitting
import RequestProject.Reuse.MatrixPivotReindexCokernel
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! UNCOMPILED induction; MatrixPivotReindexCokernel is a pending dependency.
No free-cokernel premise, depth theorem or group realization. -/
noncomputable section
namespace VasiuICM
universe uA

theorem localMatrixFactorization_exists_cokernelCoordinates :
    ∀ (A : Type uA) [CommRing A] [IsLocalRing A] (E : A)
      (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (n : ℕ)
      (Φ Ψ : Matrix (Fin n) (Fin n) A),
      Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ r : ℕ, r ≤ n ∧ Nonempty
        (matrixBlockCokernel A (Fin n) Φ ≃ₗ[A] (Fin r → A ⧸ Ideal.span {E})) := by
  intro A _ _ E hE n
  classical
  induction n with
  | zero =>
      intro Φ Ψ hp hp'
      exact ⟨0, Nat.le_refl 0, ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  | succ n ih =>
      intro Φ Ψ hp hp'
      obtain ⟨j, hu | hu⟩ := localMatrixFactorization_exists_unit_in_row
        A (Fin (n + 1)) E hE Φ Ψ hp 0
      · obtain ⟨er, ec, hr, hc, hrs, hcs, hu0, hp0, hp0', e0, he0⟩ :=
          matrixPivotReindex_exists_cokernelEquiv A n E Φ Ψ 0 j hu hp hp'
        let Φ₀ : Matrix (PUnit.{1} ⊕ Fin n) (PUnit.{1} ⊕ Fin n) A := Φ.submatrix er ec
        let Ψ₀ : Matrix (PUnit.{1} ⊕ Fin n) (PUnit.{1} ⊕ Fin n) A := Ψ.submatrix ec er
        obtain ⟨L, R, Li, Ri, B, C, hLLi, hLiL, hRRi, hRiR, hB, hC, hBC, hCB⟩ :=
          matrixFactorization_unitPivot_blocks A n E Φ₀ Ψ₀ hu0 hp0 hp0'
        obtain ⟨echange, hechange⟩ := matrixIndependentChange_exists_cokernelEquiv
          A (PUnit ⊕ Fin n) Φ₀
          (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)
          L R Li Ri hLLi hLiL hRRi hRiR hB.symm
        obtain ⟨r, hrank, ⟨eres⟩⟩ := ih B C hBC hCB
        exact ⟨r, Nat.le_trans hrank (Nat.le_succ n),
          ⟨((e0.trans echange).trans (matrixBlockOneCokernelEquiv A (Fin n) B)).trans eres⟩⟩
      · obtain ⟨er, ec, hr, hc, hrs, hcs, hu0, hp0, hp0', eswap, heswap⟩ :=
          matrixPivotReindex_exists_cokernelEquiv A n E Ψ Φ j 0 hu hp' hp
        let Ψ₀ : Matrix (PUnit.{1} ⊕ Fin n) (PUnit.{1} ⊕ Fin n) A := Ψ.submatrix er ec
        let Φ₀ : Matrix (PUnit.{1} ⊕ Fin n) (PUnit.{1} ⊕ Fin n) A := Φ.submatrix ec er
        obtain ⟨e0, he0⟩ :=
          matrixPivotReindex_exists_companionCokernelEquiv A n Φ er ec
        obtain ⟨L, R, Li, Ri, B, C, hLLi, hLiL, hRRi, hRiR, hB, hC, hBC, hCB⟩ :=
          matrixFactorization_unitPivot_blocks A n E Ψ₀ Φ₀ hu0 hp0 hp0'
        obtain ⟨echange, hechange⟩ := matrixIndependentChange_exists_cokernelEquiv
          A (PUnit ⊕ Fin n) Φ₀
          (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 C)
          Ri Li R L hRiR hRRi hLiL hLLi hC.symm
        obtain ⟨r, hrank, ⟨eres⟩⟩ := ih C B hCB hBC
        let K := A ⧸ Ideal.span {E}
        let eprod : (K × matrixBlockCokernel A (Fin n) C) ≃ₗ[A]
            (K × (Fin r → K)) := (LinearEquiv.refl A K).prodCongr eres
        let estep : (K × (Fin r → K)) ≃ₗ[A] (Fin (r + 1) → K) :=
          (LinearEquiv.piOptionEquivProd A (M := fun _ : Option (Fin r) => K)).symm.trans
            (LinearEquiv.funCongrLeft A K (finSuccEquiv r))
        exact ⟨r + 1, Nat.succ_le_succ hrank,
          ⟨((((e0.trans echange).trans (matrixBlockScalarCokernelEquiv A (Fin n) E C)).trans
            eprod).trans estep)⟩⟩

theorem localMatrixFactorization_exists_nativeResidueBasis :
    ∀ (A : Type uA) [CommRing A] [IsLocalRing A] (E : A)
      (hE : E ∉ (IsLocalRing.maximalIdeal A) ^ 2) (n : ℕ)
      (Φ Ψ : Matrix (Fin n) (Fin n) A),
      Φ * Ψ = E • 1 → Ψ * Φ = E • 1 →
      ∃ ht : Module.IsTorsionBy A (matrixBlockCokernel A (Fin n) Φ) E,
        letI := ht.module
        ∃ r : ℕ, r ≤ n ∧
          Nonempty (Module.Basis (Fin r) (A ⧸ Ideal.span {E})
            (matrixBlockCokernel A (Fin n) Φ)) ∧
          Module.Finite (A ⧸ Ideal.span {E}) (matrixBlockCokernel A (Fin n) Φ) ∧
          Module.Free (A ⧸ Ideal.span {E}) (matrixBlockCokernel A (Fin n) Φ) := by
  intro A _ _ E hE n Φ Ψ hp hp'
  classical
  obtain ⟨r, hrank, ⟨e⟩⟩ :=
    localMatrixFactorization_exists_cokernelCoordinates A E hE n Φ Ψ hp hp'
  have ht : Module.IsTorsionBy A (matrixBlockCokernel A (Fin n) Φ) E := by
    apply (Module.isTorsionBy_quotient_iff (LinearMap.range Φ.mulVecLin) E).mpr
    intro x
    refine ⟨Ψ.mulVec x, ?_⟩
    change Φ.mulVec (Ψ.mulVec x) = E • x
    rw [Matrix.mulVec_mulVec, hp, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨ht, ?_⟩
  letI := ht.module
  let ebar : matrixBlockCokernel A (Fin n) Φ ≃ₗ[A ⧸ Ideal.span {E}]
      (Fin r → A ⧸ Ideal.span {E}) :=
    { e.toAddEquiv with
      map_smul' := by
        intro a z
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e (a • z) = a • e z
        exact e.map_smul a z }
  let b := (Pi.basisFun (A ⧸ Ideal.span {E}) (Fin r)).map ebar.symm
  exact ⟨r, hrank, ⟨b⟩, Module.Finite.of_basis b, Module.Free.of_basis b⟩

end VasiuICM
#print axioms VasiuICM.localMatrixFactorization_exists_cokernelCoordinates
#print axioms VasiuICM.localMatrixFactorization_exists_nativeResidueBasis
