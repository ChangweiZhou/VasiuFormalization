import RequestProject.Reuse.MatrixBlockCokernelSplitting
import Mathlib.Algebra.Module.Torsion.Basic

/-! UNCOMPILED native residue actions on actual block cokernels. -/
noncomputable section
namespace VasiuICM
universe uA uI

theorem matrixBlockOneCokernel_exists_residueEquiv :
    ∀ (A : Type uA) [CommRing A] (ι : Type uI) [Fintype ι] [DecidableEq ι]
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
          Submodule.Quotient.mk (x ∘ Sum.inr) := by
  intro A _ ι _ _ E B ht₁
  let e := matrixBlockOneCokernelEquiv A ι B
  have ht : Module.IsTorsionBy A
      (matrixBlockCokernel A (PUnit ⊕ ι)
        (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)) E := by
    intro z
    apply e.injective
    rw [map_smul, map_zero]
    exact ht₁ (x := e z)
  refine ⟨ht, ?_⟩
  letI := ht.module
  letI := ht₁.module
  let C : matrixBlockCokernel A (PUnit ⊕ ι)
      (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)
        ≃ₗ[A ⧸ Ideal.span {E}] matrixBlockCokernel A ι B :=
    { e.toAddEquiv with
      map_smul' := by
        intro a z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e (r • z) = r • e z
        exact e.map_smul r z }
  refine ⟨C, ?_⟩
  intro x
  exact matrixBlockOneCokernelEquiv_mk A ι B x

theorem matrixBlockScalarCokernel_exists_residueEquiv :
    ∀ (A : Type uA) [CommRing A] (ι : Type uI) [Fintype ι] [DecidableEq ι]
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
            Submodule.Quotient.mk (x ∘ Sum.inr)) := by
  intro A _ ι _ _ E B ht₁
  let e := matrixBlockScalarCokernelEquiv A ι E B
  have hE : (Ideal.Quotient.mk (Ideal.span {E})) E = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton E))
  have hres : ∀ a : A ⧸ Ideal.span {E}, E • a = 0 := by
    intro a
    change (Ideal.Quotient.mk (Ideal.span {E}) E) * a = 0
    rw [hE, zero_mul]
  have ht : Module.IsTorsionBy A
      (matrixBlockCokernel A (PUnit ⊕ ι)
        (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B)) E := by
    intro z
    apply e.injective
    rw [map_smul, map_zero]
    exact Prod.ext (hres (e z).1) (ht₁ (x := (e z).2))
  refine ⟨ht, ?_⟩
  letI := ht.module
  letI := ht₁.module
  let C : matrixBlockCokernel A (PUnit ⊕ ι)
      (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B)
        ≃ₗ[A ⧸ Ideal.span {E}]
          (A ⧸ Ideal.span {E}) × matrixBlockCokernel A ι B :=
    { e.toAddEquiv with
      map_smul' := by
        intro a z
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        change e (r • z) = r • e z
        exact e.map_smul r z }
  refine ⟨C, ?_⟩
  intro x
  exact matrixBlockScalarCokernelEquiv_mk A ι E B x

end VasiuICM
#print axioms VasiuICM.matrixBlockOneCokernel_exists_residueEquiv
#print axioms VasiuICM.matrixBlockScalarCokernel_exists_residueEquiv
