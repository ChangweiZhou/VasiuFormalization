import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! UNCOMPILED independent row/column change on the actual column-vector cokernel. -/
noncomputable section
namespace VasiuICM
universe uA uI

theorem matrixIndependentChange_exists_cokernelEquiv :
    ∀ (A : Type uA) [CommRing A] (ι : Type uI) [Fintype ι] [DecidableEq ι]
      (Φ D L R Li Ri : Matrix ι ι A),
      L * Li = 1 → Li * L = 1 → R * Ri = 1 → Ri * R = 1 →
      D = L * Φ * R →
      ∃ C : ((ι → A) ⧸ LinearMap.range Φ.mulVecLin) ≃ₗ[A]
          ((ι → A) ⧸ LinearMap.range D.mulVecLin),
        ∀ x : ι → A, C (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (L.mulVec x) := by
  intro A _ ι _ _ Φ D L R Li Ri hLLi hLiL hRRi hRiR hD
  have hL : L.mulVecLin.comp Li.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hLLi, Matrix.mulVecLin_one]
  have hLi : Li.mulVecLin.comp L.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hLiL, Matrix.mulVecLin_one]
  have hR : R.mulVecLin.comp Ri.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hRRi, Matrix.mulVecLin_one]
  have hRi : Ri.mulVecLin.comp R.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hRiR, Matrix.mulVecLin_one]
  let eL : (ι → A) ≃ₗ[A] (ι → A) := LinearEquiv.ofLinear L.mulVecLin Li.mulVecLin hL hLi
  let eR : (ι → A) ≃ₗ[A] (ι → A) := LinearEquiv.ofLinear R.mulVecLin Ri.mulVecLin hR hRi
  have hRrange : LinearMap.range R.mulVecLin = ⊤ := eR.range
  have hmap : (LinearMap.range Φ.mulVecLin).map eL.toLinearMap =
      LinearMap.range D.mulVecLin := by
    calc
      (LinearMap.range Φ.mulVecLin).map eL.toLinearMap =
          LinearMap.range (L * Φ).mulVecLin := by
        rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
        rfl
      _ = LinearMap.range D.mulVecLin := by
        rw [hD, Matrix.mulVecLin_mul (L * Φ) R]
        exact (LinearMap.range_comp_of_range_eq_top (L * Φ).mulVecLin hRrange).symm
  refine ⟨Submodule.Quotient.equiv (LinearMap.range Φ.mulVecLin)
    (LinearMap.range D.mulVecLin) eL hmap, ?_⟩
  intro x
  rfl

end VasiuICM
#print axioms VasiuICM.matrixIndependentChange_exists_cokernelEquiv
