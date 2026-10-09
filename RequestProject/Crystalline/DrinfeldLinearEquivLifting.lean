import RequestProject.Crystalline.DrinfeldMatrixLifting
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Lifting the actual two-coordinate basis change

Every linear automorphism of the lower-level index module lifts to a linear
automorphism of the upper-level index module. The two column identities are
stated explicitly for the genuine torsion-basis generators.
-/

noncomputable section

namespace VasiuICM.DrinfeldIndex

open Matrix Module

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Entrywise reduction on the standard two-coordinate index module. -/
def reducePair (hmn : m ∣ n) (x : ZMod n × ZMod n) : ZMod m × ZMod m :=
  (ZMod.castHom hmn (ZMod m) x.1, ZMod.castHom hmn (ZMod m) x.2)

/-- An invertible matrix acts on the product module by the usual formula. -/
theorem toLinearEquiv_finTwoProd_apply
    (B : Matrix (Fin 2) (Fin 2) (ZMod n)) (hB : IsUnit B.det)
    (x : ZMod n × ZMod n) :
    Matrix.toLinearEquiv (Basis.finTwoProd (ZMod n)) B hB x =
      (B 0 0 * x.1 + B 0 1 * x.2, B 1 0 * x.1 + B 1 1 * x.2) := by
  change Matrix.toLin (Basis.finTwoProd (ZMod n)) (Basis.finTwoProd (ZMod n)) B x = _
  have hB' : B = !![B 0 0, B 0 1; B 1 0, B 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hB']
  exact Matrix.toLin_finTwoProd_apply _ _ _ _ x

/-- A prescribed lower-level linear basis change lifts on both actual basis
generators, with no coprimality assumption on the quotient of the levels. -/
theorem exists_linearEquiv_lift_generators (hmn : m ∣ n)
    (a : (ZMod m × ZMod m) ≃ₗ[ZMod m] (ZMod m × ZMod m)) :
    ∃ b : (ZMod n × ZMod n) ≃ₗ[ZMod n] (ZMod n × ZMod n),
      reducePair hmn (b (1, 0)) = a (1, 0) ∧
      reducePair hmn (b (0, 1)) = a (0, 1) := by
  let bm := Basis.finTwoProd (ZMod m)
  let A := LinearMap.toMatrix bm bm a.toLinearMap
  have ha : IsUnit a.toLinearMap :=
    (LinearMap.GeneralLinearGroup.ofLinearEquiv a).isUnit
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp ((LinearMap.isUnit_toMatrix_iff bm).mpr ha)
  obtain ⟨B, hB, hBA⟩ := exists_matrix_lift hmn A hA
  let b := Matrix.toLinearEquiv (Basis.finTwoProd (ZMod n)) B hB
  have hentry (i j : Fin 2) :
      ZMod.castHom hmn (ZMod m) (B i j) = A i j :=
    congrFun (congrFun hBA i) j
  have hcol0 : (A 0 0, A 1 0) = a (1, 0) := by
    simp [A, bm, LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]
  have hcol1 : (A 0 1, A 1 1) = a (0, 1) := by
    simp [A, bm, LinearMap.toMatrix_apply, Basis.coe_finTwoProd_repr]
  refine ⟨b, ?_, ?_⟩
  · calc
      reducePair hmn (b (1, 0)) =
          (ZMod.castHom hmn (ZMod m) (B 0 0),
            ZMod.castHom hmn (ZMod m) (B 1 0)) := by
        change reducePair hmn (Matrix.toLinearEquiv
          (Basis.finTwoProd (ZMod n)) B hB (1, 0)) = _
        rw [toLinearEquiv_finTwoProd_apply]
        simp [reducePair]
      _ = (A 0 0, A 1 0) := Prod.ext (hentry 0 0) (hentry 1 0)
      _ = a (1, 0) := hcol0
  · calc
      reducePair hmn (b (0, 1)) =
          (ZMod.castHom hmn (ZMod m) (B 0 1),
            ZMod.castHom hmn (ZMod m) (B 1 1)) := by
        change reducePair hmn (Matrix.toLinearEquiv
          (Basis.finTwoProd (ZMod n)) B hB (0, 1)) = _
        rw [toLinearEquiv_finTwoProd_apply]
        simp [reducePair]
      _ = (A 0 1, A 1 1) := Prod.ext (hentry 0 1) (hentry 1 1)
      _ = a (0, 1) := hcol1

end VasiuICM.DrinfeldIndex

