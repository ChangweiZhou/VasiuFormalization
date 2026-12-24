import RequestProject.Vasiu.LaurentWeightCechTupleContraction
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.Pigeonhole

/-! A bounded alternating realization of Laurent-weight tuple cochains.
Native alternating maps enforce repeated-index vanishing without dividing by
factorials, hence work over arbitrary coefficient rings. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {R : Type u} [CommRing R] {N : ℕ}

abbrev LaurentAlternatingCochain (R : Type u) [CommRing R] (N m : ℕ) :=
  AlternatingMap R (Fin N → R) R (Fin m)

def alternatingTupleEval {m : ℕ} (c : LaurentAlternatingCochain R N m)
    (v : Fin m → Fin N) : R := c (fun i => Pi.basisFun R (Fin N) (v i))

theorem alternatingTupleEval_injective {m : ℕ} :
    Function.Injective (alternatingTupleEval (R := R) (N := N) (m := m)) := by
  intro c d h
  have hh : c.toMultilinearMap = d.toMultilinearMap := by
    apply Module.Basis.ext_multilinear (fun _ : Fin m => Pi.basisFun R (Fin N))
    intro v
    exact congrFun h v
  apply AlternatingMap.ext
  intro v
  exact congrArg (fun f : MultilinearMap (RingHom.id R) (fun _ : Fin m => Fin N → R) R => f v) hh

theorem laurentAlternatingCochain_eq_zero_of_lt {m : ℕ} (hm : N < m)
    (c : LaurentAlternatingCochain R N m) : c = 0 := by
  apply alternatingTupleEval_injective
  funext v
  obtain ⟨i,j,hij,hv⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simpa using! hm)
  change c (fun a => Pi.basisFun R (Fin N) (v a)) = 0
  exact c.map_eq_zero_of_eq _ (congrArg (Pi.basisFun R (Fin N)) hv) hij

def coordinateSumLinear (R : Type u) [CommRing R] (N : ℕ) : (Fin N → R) →ₗ[R] R where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by simp [Finset.mul_sum]

@[simp] theorem coordinateSumLinear_basis (i : Fin N) :
    coordinateSumLinear R N (Pi.basisFun R (Fin N) i) = 1 := by
  simp [coordinateSumLinear, Pi.basisFun_apply]

def alternatingCechDifferential {m : ℕ} (c : LaurentAlternatingCochain R N m) :
    LaurentAlternatingCochain R N (m + 1) :=
  AlternatingMap.alternatizeUncurryFin ((coordinateSumLinear R N).smulRight c)

def alternatingCechInsert {m : ℕ} (k : Fin N)
    (c : LaurentAlternatingCochain R N (m + 1)) : LaurentAlternatingCochain R N m :=
  c.curryLeft (Pi.basisFun R (Fin N) k)

theorem alternatingTupleEval_differential {m : ℕ}
    (c : LaurentAlternatingCochain R N m) :
    alternatingTupleEval (alternatingCechDifferential c) =
      tupleCechDifferential (alternatingTupleEval c) := by
  funext v
  simp [alternatingTupleEval, alternatingCechDifferential,
    AlternatingMap.alternatizeUncurryFin_apply, tupleCechDifferential,
    Fin.removeNth, zsmul_eq_mul, coordinateSumLinear] <;> rfl

theorem alternatingTupleEval_insert {m : ℕ} (k : Fin N)
    (c : LaurentAlternatingCochain R N (m + 1)) :
    alternatingTupleEval (alternatingCechInsert k c) =
      tupleCechInsert k (alternatingTupleEval c) := by
  funext v
  change c (Fin.cons (α := fun _ => Fin N → R) (Pi.basisFun R (Fin N) k)
      (fun i => Pi.basisFun R (Fin N) (v i))) =
    c (fun i => Pi.basisFun R (Fin N) (Fin.cons (α := fun _ => Fin N) k v i))
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem alternatingCech_insert_differential {m : ℕ} (k : Fin N)
    (c : LaurentAlternatingCochain R N (m + 1)) :
    alternatingCechInsert k (alternatingCechDifferential c) +
      alternatingCechDifferential (alternatingCechInsert k c) = c := by
  apply alternatingTupleEval_injective
  funext v
  change alternatingTupleEval (alternatingCechInsert k (alternatingCechDifferential c)) v +
    alternatingTupleEval (alternatingCechDifferential (alternatingCechInsert k c)) v =
      alternatingTupleEval c v
  rw [alternatingTupleEval_insert, alternatingTupleEval_differential,
    alternatingTupleEval_differential, alternatingTupleEval_insert]
  exact tupleCech_insert_differential k (alternatingTupleEval c) v

end VasiuICM
#print axioms VasiuICM.alternatingTupleEval_injective
#print axioms VasiuICM.laurentAlternatingCochain_eq_zero_of_lt
#print axioms VasiuICM.alternatingTupleEval_differential
#print axioms VasiuICM.alternatingTupleEval_insert
#print axioms VasiuICM.alternatingCech_insert_differential
