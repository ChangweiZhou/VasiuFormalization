import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The perfect matrix trace pairing

This file constructs the pairing `(A,B) ↦ Matrix.trace (A * B)` and proves it
perfect over an arbitrary commutative ring, including for an empty index type.
It formalizes the matrix calculation underlying the trace pairing in the first
paragraph of Proposition `prop:lie-recovery` of
`Vasiu_integral_models_streamlined.tex`.
-/

universe uR uι

noncomputable section

variable (R : Type uR) (ι : Type uι) [CommRing R] [Fintype ι]
  [DecidableEq ι]

/-- **Matrix form of the trace pairing in Proposition `prop:lie-recovery`.**
It sends `A` to the functional `B ↦ trace (A * B)`. -/
noncomputable def matrixTracePairing :
    Matrix ι ι R →ₗ[R] Module.Dual R (Matrix ι ι R) where
  toFun A := (Matrix.traceLinearMap ι R R).comp (LinearMap.mulLeft R A)
  map_add' A B := by
    ext C
    simp [Matrix.trace_add, add_mul]
  map_smul' r A := by
    ext C
    simp

/-- **Evaluation formula for the matrix trace pairing used in Proposition
`prop:lie-recovery`.** -/
@[simp] theorem matrixTracePairing_apply (A B : Matrix ι ι R) :
    matrixTracePairing R ι A B = Matrix.trace (A * B) := rfl

/-- **Entry-sum formula for the matrix trace pairing in Proposition
`prop:lie-recovery`: `trace (AB) = ∑ i,j, A i j * B j i`.** -/
theorem matrixTracePairing_apply_entry_sum (A B : Matrix ι ι R) :
    matrixTracePairing R ι A B = ∑ i, ∑ j, A i j * B j i := by
  simp [matrixTracePairing_apply, Matrix.trace, Matrix.mul_apply]

/-- **Symmetry `trace (AB) = trace (BA)` of the matrix pairing used in
Proposition `prop:lie-recovery`.** -/
theorem matrixTracePairing_symmetric (A B : Matrix ι ι R) :
    matrixTracePairing R ι A B = matrixTracePairing R ι B A := by
  simp [matrixTracePairing_apply]
  rw [Matrix.trace_mul_comm]

/-- Explicit inverse to the matrix trace pairing from Proposition
`prop:lie-recovery`: its `(i,j)` entry is evaluation on `E_{ji}`. -/
noncomputable def matrixTracePairingInverse :
    Module.Dual R (Matrix ι ι R) →ₗ[R] Matrix ι ι R where
  toFun f i j := f (Matrix.single j i 1)
  map_add' f g := by
    ext i j
    simp
  map_smul' r f := by
    ext i j
    simp

/-- The explicit inverse recovers every matrix under the trace pairing from
Proposition `prop:lie-recovery`. -/
theorem matrixTracePairingInverse_left (A : Matrix ι ι R) :
    matrixTracePairingInverse R ι (matrixTracePairing R ι A) = A := by
  ext i j
  simp [matrixTracePairingInverse, matrixTracePairing_apply]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [hbi.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The explicit inverse recovers every functional under the trace pairing
from Proposition `prop:lie-recovery`. -/
theorem matrixTracePairingInverse_right
    (f : Module.Dual R (Matrix ι ι R)) :
    matrixTracePairing R ι (matrixTracePairingInverse R ι f) = f := by
  apply LinearMap.ext
  intro B
  rw [matrixTracePairing_apply]
  -- unfold trace to entry sum
  simp only [Matrix.trace]
  conv_rhs => rw [show B = ∑ x : ι, ∑ y : ι, B x y • Matrix.single x y 1 from by
    ext i j
    simp (config := {decide := true}) [Matrix.sum_apply, Matrix.single_apply]
    rw [eq_comm, Finset.sum_eq_single i (fun k _ hk => by
      rw [Finset.sum_eq_zero]
      intro l _
      simp [hk]) (fun hi => False.elim (hi (Finset.mem_univ i)))]
    simp]
  -- LHS: ∑ i, (matrixTracePairingInverse f * B) i i
  -- RHS: f (∑ x y, B x y • Matrix.single x y 1) = ∑ x y, B x y * f (Matrix.single x y 1)
  simp [Matrix.mul_apply, Matrix.diag]
  -- unfold matrixTracePairingInverse definition
  simp [matrixTracePairingInverse]
  -- LHS: ∑ x, ∑ j, f (Matrix.single j x 1) * B j x
  -- RHS: ∑ x, ∑ x_1, f (Matrix.single x x_1 (B x x_1))
  -- Swap order of summation on LHS, then use linearity
  rw [Finset.sum_comm]
  congr 1
  ext i
  congr 1
  ext j
  rw [mul_comm]
  conv_rhs => rw [show Matrix.single i j (B i j) = B i j • Matrix.single i j 1 from by
    ext a b; simp [Matrix.single]]
  rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- **Perfect matrix trace pairing in Proposition `prop:lie-recovery`.**
This is an equivalence over every commutative ring and handles the empty index
type without a nonemptiness hypothesis. -/
noncomputable def matrixTracePairingEquiv :
    Matrix ι ι R ≃ₗ[R] Module.Dual R (Matrix ι ι R) :=
  LinearEquiv.ofLinear (matrixTracePairing R ι) (matrixTracePairingInverse R ι)
    (LinearMap.ext fun f => matrixTracePairingInverse_right R ι f)
    (LinearMap.ext fun A => matrixTracePairingInverse_left R ι A)

/-- The perfect matrix trace-pairing equivalence evaluates as `trace (AB)`,
as asserted in Proposition `prop:lie-recovery`. -/
@[simp] theorem matrixTracePairingEquiv_apply (A B : Matrix ι ι R) :
    matrixTracePairingEquiv R ι A B = Matrix.trace (A * B) := rfl
