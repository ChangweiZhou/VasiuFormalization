import RequestProject.Reuse.MatrixBlockCokernelResidue
noncomputable section
namespace VasiuICM
example :
    ∀ (A : Type*) [CommRing A] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (E : A) (B : Matrix ι ι A)
      (ht₁ : Module.IsTorsionBy A (matrixBlockCokernel A ι B) E),
    ∃ ht : Module.IsTorsionBy A
        (matrixBlockCokernel A (PUnit ⊕ ι)
          (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)) E,
      letI := ht.module
      letI := ht₁.module
      ∃ C : matrixBlockCokernel A (PUnit ⊕ ι)
          (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)
            ≃ₗ[A ⧸ Ideal.span {E}] matrixBlockCokernel A ι B,
        ∀ x : PUnit ⊕ ι → A, C (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (x ∘ Sum.inr) :=
  matrixBlockOneCokernel_exists_residueEquiv

example :
    ∀ (A : Type*) [CommRing A] (ι : Type*) [Fintype ι] [DecidableEq ι]
      (E : A) (B : Matrix ι ι A)
      (ht₁ : Module.IsTorsionBy A (matrixBlockCokernel A ι B) E),
    ∃ ht : Module.IsTorsionBy A
        (matrixBlockCokernel A (PUnit ⊕ ι)
          (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B)) E,
      letI := ht.module
      letI := ht₁.module
      ∃ C : matrixBlockCokernel A (PUnit ⊕ ι)
          (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B)
            ≃ₗ[A ⧸ Ideal.span {E}]
              (A ⧸ Ideal.span {E}) × matrixBlockCokernel A ι B,
        ∀ x : PUnit ⊕ ι → A, C (Submodule.Quotient.mk x) =
          (Submodule.Quotient.mk (x (Sum.inl PUnit.unit)),
            Submodule.Quotient.mk (x ∘ Sum.inr)) :=
  matrixBlockScalarCokernel_exists_residueEquiv

end VasiuICM
