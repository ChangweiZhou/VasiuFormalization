import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.Matrix.Block

/-! UNCOMPILED TA candidate. Actual block cokernels, A-linear only. -/
noncomputable section
namespace VasiuICM
universe uA uI
variable (A : Type uA) [CommRing A] (ι : Type uI) [Fintype ι] [DecidableEq ι]

abbrev matrixBlockCokernel (B : Matrix ι ι A) :=
  (ι → A) ⧸ LinearMap.range B.mulVecLin

def matrixBlockOneProjection (B : Matrix ι ι A) :
    (PUnit ⊕ ι → A) →ₗ[A] matrixBlockCokernel A ι B where
  toFun x := Submodule.Quotient.mk (x ∘ Sum.inr)
  map_add' x y := by change Submodule.Quotient.mk ((x ∘ Sum.inr) + (y ∘ Sum.inr)) = _; exact map_add (LinearMap.range B.mulVecLin).mkQ _ _
  map_smul' a x := by change Submodule.Quotient.mk (a • (x ∘ Sum.inr)) = _; exact map_smul (LinearMap.range B.mulVecLin).mkQ _ _

def matrixBlockScalarProjection (E : A) (B : Matrix ι ι A) :
    (PUnit ⊕ ι → A) →ₗ[A] (A ⧸ Ideal.span {E}) × matrixBlockCokernel A ι B where
  toFun x := (Submodule.Quotient.mk (x (Sum.inl PUnit.unit)),
    Submodule.Quotient.mk (x ∘ Sum.inr))
  map_add' x y := by
    apply Prod.ext
    · exact map_add (Ideal.span {E}).mkQ _ _
    · exact map_add (LinearMap.range B.mulVecLin).mkQ _ _
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul (Ideal.span {E}).mkQ _ _
    · exact map_smul (LinearMap.range B.mulVecLin).mkQ _ _

theorem matrixBlockOneProjection_surjective (B : Matrix ι ι A) :
    Function.Surjective (matrixBlockOneProjection A ι B) := by
  intro q
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B.mulVecLin) q
  exact ⟨Sum.elim (fun _ => 0) y, rfl⟩

theorem matrixBlockScalarProjection_surjective (E : A) (B : Matrix ι ι A) :
    Function.Surjective (matrixBlockScalarProjection A ι E B) := by
  rintro ⟨a, q⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {E}) a
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range B.mulVecLin) q
  exact ⟨Sum.elim (fun _ => a) y, rfl⟩

theorem matrixBlockOneProjection_ker (B : Matrix ι ι A) :
    LinearMap.ker (matrixBlockOneProjection A ι B) =
      LinearMap.range (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B).mulVecLin := by
  ext x
  change (Submodule.Quotient.mk (x ∘ Sum.inr) : matrixBlockCokernel A ι B) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Sum.elim (x ∘ Sum.inl) y, ?_⟩
    change (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B).mulVec _ = x
    rw [Matrix.fromBlocks_mulVec]
    ext i
    cases i with
    | inl i => simp
    | inr i => simpa using! congrFun hy i
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ Sum.inr, ?_⟩
    ext i
    have h := congrFun hy (Sum.inr i)
    simpa [Matrix.mulVecLin, Matrix.fromBlocks_mulVec] using! h

theorem matrixBlockScalarProjection_ker (E : A) (B : Matrix ι ι A) :
    LinearMap.ker (matrixBlockScalarProjection A ι E B) =
      LinearMap.range (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B).mulVecLin := by
  ext x
  change ((Submodule.Quotient.mk (x (Sum.inl PUnit.unit)) : A ⧸ Ideal.span {E}),
    (Submodule.Quotient.mk (x ∘ Sum.inr) : matrixBlockCokernel A ι B)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨ha, y, hy⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨Sum.elim (fun _ => a) y, ?_⟩
    change (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B).mulVec _ = x
    rw [Matrix.fromBlocks_mulVec]
    ext i
    cases i with
    | inl i => cases i; simpa [Matrix.smul_mulVec] using! ha.symm
    | inr i => simpa using! congrFun hy i
  · rintro ⟨y, hy⟩
    constructor
    · apply Ideal.mem_span_singleton.mpr
      refine ⟨y (Sum.inl PUnit.unit), ?_⟩
      have h := congrFun hy (Sum.inl PUnit.unit)
      simpa [Matrix.mulVecLin, Matrix.fromBlocks_mulVec, Matrix.smul_mulVec] using! h.symm
    · refine ⟨y ∘ Sum.inr, ?_⟩
      ext i
      have h := congrFun hy (Sum.inr i)
      simpa [Matrix.mulVecLin, Matrix.fromBlocks_mulVec] using! h

def matrixBlockOneCokernelEquiv (B : Matrix ι ι A) :
    matrixBlockCokernel A (PUnit ⊕ ι) (Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 B)
      ≃ₗ[A] matrixBlockCokernel A ι B :=
  (Submodule.quotEquivOfEq _ _ (matrixBlockOneProjection_ker A ι B).symm).trans
    ((matrixBlockOneProjection A ι B).quotKerEquivOfSurjective
      (matrixBlockOneProjection_surjective A ι B))

def matrixBlockScalarCokernelEquiv (E : A) (B : Matrix ι ι A) :
    matrixBlockCokernel A (PUnit ⊕ ι) (Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 B)
      ≃ₗ[A] (A ⧸ Ideal.span {E}) × matrixBlockCokernel A ι B :=
  (Submodule.quotEquivOfEq _ _ (matrixBlockScalarProjection_ker A ι E B).symm).trans
    ((matrixBlockScalarProjection A ι E B).quotKerEquivOfSurjective
      (matrixBlockScalarProjection_surjective A ι E B))

theorem matrixBlockOneCokernelEquiv_mk (B : Matrix ι ι A) (x : PUnit ⊕ ι → A) :
    matrixBlockOneCokernelEquiv A ι B (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x ∘ Sum.inr) := rfl

theorem matrixBlockScalarCokernelEquiv_mk (E : A) (B : Matrix ι ι A) (x : PUnit ⊕ ι → A) :
    matrixBlockScalarCokernelEquiv A ι E B (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk (x (Sum.inl PUnit.unit)), Submodule.Quotient.mk (x ∘ Sum.inr)) := rfl

end VasiuICM
#print axioms VasiuICM.matrixBlockOneCokernelEquiv
#print axioms VasiuICM.matrixBlockScalarCokernelEquiv
