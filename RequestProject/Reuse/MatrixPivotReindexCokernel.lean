import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! UNCOMPILED arbitrary pivot reindexing and actual cross-carrier cokernel transport. -/
noncomputable section
namespace VasiuICM
universe uA

theorem matrixPivotReindex_exists_cokernelEquiv :
    ∀ (A : Type uA) [CommRing A] (n : ℕ) (E : A)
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
            Submodule.Quotient.mk (fun a => x (eRow a)) := by
  intro A _ n E Φ Ψ i j hu hp hp'
  classical
  let eRow : PUnit ⊕ Fin n ≃ Fin (n + 1) :=
    ((finSuccEquiv' i).trans ((Equiv.optionEquivSumPUnit (Fin n)).trans
      (Equiv.sumComm (Fin n) PUnit))).symm
  let eCol : PUnit ⊕ Fin n ≃ Fin (n + 1) :=
    ((finSuccEquiv' j).trans ((Equiv.optionEquivSumPUnit (Fin n)).trans
      (Equiv.sumComm (Fin n) PUnit))).symm
  have hr : eRow (Sum.inl PUnit.unit) = i := by simp [eRow]
  have hc : eCol (Sum.inl PUnit.unit) = j := by simp [eCol]
  have hrs : ∀ a : Fin n, eRow (Sum.inr a) = i.succAbove a := by
    intro a
    simp [eRow]
  have hcs : ∀ a : Fin n, eCol (Sum.inr a) = j.succAbove a := by
    intro a
    simp [eCol]
  let Φ₀ := Φ.submatrix eRow eCol
  let Ψ₀ := Ψ.submatrix eCol eRow
  have hu0 : IsUnit (Φ₀ (Sum.inl PUnit.unit) (Sum.inl PUnit.unit)) := by
    change IsUnit (Φ (eRow (Sum.inl PUnit.unit)) (eCol (Sum.inl PUnit.unit)))
    rw [hr, hc]
    exact hu
  have hp0 : Φ₀ * Ψ₀ = E • 1 := by
    change Φ.submatrix eRow eCol * Ψ.submatrix eCol eRow = _
    rw [Matrix.submatrix_mul_equiv Φ Ψ eRow eCol eRow, hp,
      Matrix.submatrix_smul]
    simp only [Pi.smul_apply, Matrix.submatrix_one_equiv]
  have hp0' : Ψ₀ * Φ₀ = E • 1 := by
    change Ψ.submatrix eCol eRow * Φ.submatrix eRow eCol = _
    rw [Matrix.submatrix_mul_equiv Ψ Φ eCol eRow eCol, hp',
      Matrix.submatrix_smul]
    simp only [Pi.smul_apply, Matrix.submatrix_one_equiv]
  let eV := LinearEquiv.funCongrLeft A A eRow
  let eU := LinearEquiv.funCongrLeft A A eCol
  have hlin : Φ₀.mulVecLin =
      (eV.toLinearMap.comp Φ.mulVecLin).comp eU.symm.toLinearMap :=
    Matrix.mulVecLin_submatrix eRow eCol Φ
  have hmap : (LinearMap.range Φ.mulVecLin).map eV.toLinearMap =
      LinearMap.range Φ₀.mulVecLin := by
    calc
      (LinearMap.range Φ.mulVecLin).map eV.toLinearMap =
          LinearMap.range (eV.toLinearMap.comp Φ.mulVecLin) :=
        (LinearMap.range_comp Φ.mulVecLin eV.toLinearMap).symm
      _ = LinearMap.range Φ₀.mulVecLin := by
        rw [hlin]
        exact (LinearMap.range_comp_of_range_eq_top
          (eV.toLinearMap.comp Φ.mulVecLin) eU.symm.range).symm
  refine ⟨eRow, eCol, hr, hc, hrs, hcs, hu0, hp0, hp0',
    Submodule.Quotient.equiv (LinearMap.range Φ.mulVecLin)
      (LinearMap.range Φ₀.mulVecLin) eV hmap, ?_⟩
  intro x
  rfl

end VasiuICM
#print axioms VasiuICM.matrixPivotReindex_exists_cokernelEquiv

namespace VasiuICM
universe uB
/-- Companion transport for the same independent row/column equivalences.
In a swapped pivot this transports the original matrix, not the pivoted companion. -/
theorem matrixPivotReindex_exists_companionCokernelEquiv
    (A : Type uB) [CommRing A] (n : ℕ)
    (Ψ : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (eRow eCol : PUnit ⊕ Fin n ≃ Fin (n + 1)) :
    ∃ C : ((Fin (n + 1) → A) ⧸ LinearMap.range Ψ.mulVecLin) ≃ₗ[A]
        (((PUnit ⊕ Fin n) → A) ⧸ LinearMap.range (Ψ.submatrix eCol eRow).mulVecLin),
      ∀ x : Fin (n + 1) → A, C (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk (fun a => x (eCol a)) := by
  classical
  let eV := LinearEquiv.funCongrLeft A A eCol
  let eU := LinearEquiv.funCongrLeft A A eRow
  have hlin : (Ψ.submatrix eCol eRow).mulVecLin =
      (eV.toLinearMap.comp Ψ.mulVecLin).comp eU.symm.toLinearMap :=
    Matrix.mulVecLin_submatrix eCol eRow Ψ
  have hmap : (LinearMap.range Ψ.mulVecLin).map eV.toLinearMap =
      LinearMap.range (Ψ.submatrix eCol eRow).mulVecLin := by
    calc
      (LinearMap.range Ψ.mulVecLin).map eV.toLinearMap =
          LinearMap.range (eV.toLinearMap.comp Ψ.mulVecLin) :=
        (LinearMap.range_comp Ψ.mulVecLin eV.toLinearMap).symm
      _ = LinearMap.range (Ψ.submatrix eCol eRow).mulVecLin := by
        rw [hlin]
        exact (LinearMap.range_comp_of_range_eq_top
          (eV.toLinearMap.comp Ψ.mulVecLin) eU.symm.range).symm
  refine ⟨Submodule.Quotient.equiv (LinearMap.range Ψ.mulVecLin)
    (LinearMap.range (Ψ.submatrix eCol eRow).mulVecLin) eV hmap, ?_⟩
  intro x
  rfl
end VasiuICM
#print axioms VasiuICM.matrixPivotReindex_exists_companionCokernelEquiv
