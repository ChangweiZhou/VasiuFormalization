import RequestProject.Reuse.AnthropicZModMatrixLift
import RequestProject.Crystalline.DrinfeldIndexArithmetic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Lifting invertible two-by-two residue matrices

For positive levels `m ∣ n`, every invertible coefficient matrix modulo `m`
lifts to an invertible coefficient matrix modulo `n`. The determinant unit
lifts by Mathlib's `ZMod.unitsMap_surjective`; after normalizing the first
row, the determinant-one matrix lifts all the way to the integers.

This is the algebra required to lift a prescribed lower-level torsion basis.
The geometric identification with actual divisor bases is kept separate.
-/

noncomputable section

namespace VasiuICM.DrinfeldIndex

open Matrix

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Reduction of a coefficient is exactly equality after multiplication by the
level quotient. This identifies lifted matrix entries with the actual scaled
section indices. -/
theorem scaled_eq_of_castHom_eq (hmn : m ∣ n) {x : ZMod n} {y : ZMod m}
    (h : ZMod.castHom hmn (ZMod m) x = y) :
    ((n / m : ℕ) : ZMod n) * x = ((n / m * y.val : ℕ) : ZMod n) := by
  have hv : (x.val : ZMod m) = (y.val : ZMod m) := by
    calc
      (x.val : ZMod m) = ZMod.castHom hmn (ZMod m) (x.val : ZMod n) :=
        (map_natCast _ _).symm
      _ = y := by rw [x.natCast_zmod_val, h]
      _ = (y.val : ZMod m) := y.natCast_zmod_val.symm
  have hc := (ZMod.natCast_eq_natCast_iff _ _ m).mp hv
  have hs := hc.mul_left' (n / m)
  rw [Nat.div_mul_cancel hmn] at hs
  have hz := (ZMod.natCast_eq_natCast_iff (n / m * x.val) (n / m * y.val) n).mpr hs
  simpa only [Nat.cast_mul, x.natCast_zmod_val] using! hz

/-- The existing index inclusion, after reduction, is the actual level-scaling
operation on an upper-level index. -/
theorem lower_castHom (hmn : m ∣ n) (x : ZMod n) :
    lower (n := n) (ZMod.castHom hmn (ZMod m) x) = (n / m) • x := by
  simpa only [lower, nsmul_eq_mul] using!
    (scaled_eq_of_castHom_eq hmn (x := x) rfl).symm

/-- The two-coordinate form used for the actual torsion-basis generators. -/
theorem lower_castHom_pair (hmn : m ∣ n) (x : ZMod n × ZMod n) :
    (lower (n := n) (ZMod.castHom hmn (ZMod m) x.1),
      lower (n := n) (ZMod.castHom hmn (ZMod m) x.2)) = (n / m) • x := by
  exact Prod.ext (lower_castHom hmn x.1) (lower_castHom hmn x.2)

/-- An invertible two-by-two matrix at the lower level has an invertible lift.
No coprimality of `m` and `n / m` is required. -/
theorem exists_matrix_lift (hmn : m ∣ n)
    (A : Matrix (Fin 2) (Fin 2) (ZMod m)) (hA : IsUnit A.det) :
    ∃ B : Matrix (Fin 2) (Fin 2) (ZMod n),
      IsUnit B.det ∧ B.map (ZMod.castHom hmn (ZMod m)) = A := by
  obtain ⟨u, hu⟩ := hA
  have hnormal :
      ((↑u⁻¹ : ZMod m) * A 0 0) * A 1 1 -
        ((↑u⁻¹ : ZMod m) * A 0 1) * A 1 0 = 1 := by
    calc
      _ = (↑u⁻¹ : ZMod m) * A.det := by rw [Matrix.det_fin_two]; ring
      _ = 1 := by rw [← hu]; exact u.inv_val
  obtain ⟨a, b, c, d, habcd, ha, hb, hc, hd⟩ :=
    ZModMatrixLift.exists_sl2_int_lift hnormal
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hmn u
  have hv' : ZMod.castHom hmn (ZMod m) (v : ZMod n) = (u : ZMod m) :=
    congrArg Units.val hv
  have habcd' :
      (a : ZMod n) * (d : ZMod n) - (b : ZMod n) * (c : ZMod n) = 1 := by
    have h := congrArg (fun z : ℤ => (z : ZMod n)) habcd
    push_cast at h
    exact h
  let B : Matrix (Fin 2) (Fin 2) (ZMod n) :=
    !![(v : ZMod n) * (a : ZMod n), (v : ZMod n) * (b : ZMod n);
      (c : ZMod n), (d : ZMod n)]
  have hB : B.det = (v : ZMod n) := by
    calc
      B.det = (v : ZMod n) *
          ((a : ZMod n) * (d : ZMod n) - (b : ZMod n) * (c : ZMod n)) := by
        dsimp only [B]
        rw [Matrix.det_fin_two_of]
        ring
      _ = (v : ZMod n) := by rw [habcd', mul_one]
  refine ⟨B, ?_, ?_⟩
  · rw [hB]
    exact v.isUnit
  · ext i j
    fin_cases i <;> fin_cases j
    · change ZMod.castHom hmn (ZMod m) ((v : ZMod n) * (a : ZMod n)) = A 0 0
      rw [map_mul, map_intCast, hv', ha, ← mul_assoc]
      simp
    · change ZMod.castHom hmn (ZMod m) ((v : ZMod n) * (b : ZMod n)) = A 0 1
      rw [map_mul, map_intCast, hv', hb, ← mul_assoc]
      simp
    · change ZMod.castHom hmn (ZMod m) (c : ZMod n) = A 1 0
      rw [map_intCast, hc]
    · change ZMod.castHom hmn (ZMod m) (d : ZMod n) = A 1 1
      rw [map_intCast, hd]

/-- The actual reduction homomorphism on general linear groups is surjective. -/
theorem generalLinearGroup_map_surjective (hmn : m ∣ n) :
    Function.Surjective
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (ZMod.castHom hmn (ZMod m))) := by
  intro A
  obtain ⟨B, hB, hBA⟩ := exists_matrix_lift hmn (A : Matrix (Fin 2) (Fin 2) (ZMod m))
    (Matrix.isUnits_det_units A)
  refine ⟨Matrix.GeneralLinearGroup.mk'' B hB, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change ZMod.castHom hmn (ZMod m) (B i j) = A i j
  exact congrFun (congrFun hBA i) j

end VasiuICM.DrinfeldIndex

