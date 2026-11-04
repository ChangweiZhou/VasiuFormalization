import RequestProject.Reuse.MatrixBlockCokernelSplitting
noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (ι : Type*) [Fintype ι] [DecidableEq ι]
example (B : Matrix ι ι A) :
    ((PUnit ⊕ ι → A) ⧸ LinearMap.range
      (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B).mulVecLin)
      ≃ₗ[A] ((ι → A) ⧸ LinearMap.range B.mulVecLin) :=
  matrixBlockOneCokernelEquiv A ι B
example (E : A) (B : Matrix ι ι A) :
    ((PUnit ⊕ ι → A) ⧸ LinearMap.range
      (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B).mulVecLin)
      ≃ₗ[A] (A ⧸ Ideal.span {E}) × ((ι → A) ⧸ LinearMap.range B.mulVecLin) :=
  matrixBlockScalarCokernelEquiv A ι E B
example (B : Matrix ι ι A) (x : PUnit ⊕ ι → A) :
    matrixBlockOneCokernelEquiv A ι B (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x ∘ Sum.inr) := matrixBlockOneCokernelEquiv_mk A ι B x
example (E : A) (B : Matrix ι ι A) (x : PUnit ⊕ ι → A) :
    matrixBlockScalarCokernelEquiv A ι E B (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (x (Sum.inl PUnit.unit)), Submodule.Quotient.mk (x ∘ Sum.inr)) :=
  matrixBlockScalarCokernelEquiv_mk A ι E B x
end VasiuICM
