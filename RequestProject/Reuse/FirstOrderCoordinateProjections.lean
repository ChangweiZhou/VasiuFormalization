import RequestProject.Reuse.FirstOrderCoordinateInclusions
import Mathlib.Algebra.MvPolynomial.Eval

/-! M1904 compiler-free candidate: actual first-order coordinate projections.
No coordinate bijectivity, universal element, or representation theorem is asserted. -/
noncomputable section
namespace VasiuICM.TruncatedPolynomialNilAlgebra
universe uA uσ
variable (A : Type uA) [CommRing A] (σ : Type uσ) [DecidableEq σ]
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

/-- Native square-zero unitization, retaining its actual multiplication. -/
abbrev coordinateTarget := Unitization A (VasiuSquareZeroModule.Carrier A)

/-- Evaluate one variable to the square-zero unit vector and all others to zero. -/
def coordinateEvaluation (i : σ) : polynomial A σ →ₐ[A] coordinateTarget A :=
  MvPolynomial.aeval fun j =>
    ((VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0)) : coordinateTarget A)

@[simp] theorem coordinateEvaluation_X (i j : σ) :
    coordinateEvaluation A σ i (MvPolynomial.X j) =
      ((VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0)) : coordinateTarget A) :=
  MvPolynomial.aeval_X _ _

/-- Every variable-ideal element evaluates into the augmentation kernel. -/
theorem coordinateEvaluation_mem_augmentation (i : σ) :
    variableIdeal A σ ≤ Ideal.comap (coordinateEvaluation A σ i).toRingHom
      (RingHom.ker (VasiuNilpotentSplitTest.augmentation A
        (VasiuSquareZeroModule.Carrier A))) := by
  apply Ideal.span_le.mpr
  rintro p ⟨j, rfl⟩
  change (coordinateEvaluation A σ i (MvPolynomial.X j)).fst = 0
  rw [coordinateEvaluation_X]
  rfl

/-- The actual square of the variable ideal is killed by evaluation. -/
theorem coordinateEvaluation_kills_square (i : σ) (p : polynomial A σ)
    (hp : p ∈ (variableIdeal A σ) ^ 2) : coordinateEvaluation A σ i p = 0 := by
  let K := RingHom.ker (VasiuNilpotentSplitTest.augmentation A
    (VasiuSquareZeroModule.Carrier A))
  have hmap : Ideal.map (coordinateEvaluation A σ i).toRingHom (variableIdeal A σ) ≤ K :=
    Ideal.map_le_iff_le_comap.mpr (coordinateEvaluation_mem_augmentation A σ i)
  have hpow : Ideal.map (coordinateEvaluation A σ i).toRingHom
      ((variableIdeal A σ) ^ 2) ≤ K ^ 2 := by
    rw [Ideal.map_pow, pow_two, pow_two]
    exact mul_le_mul' hmap hmap
  have hzero : K ^ 2 = ⊥ := VasiuSquareZeroModule.augmentation_square_zero A A
  have hmem := hpow (Ideal.mem_map_of_mem (coordinateEvaluation A σ i).toRingHom hp)
  rw [hzero] at hmem
  exact Ideal.mem_bot.mp hmem

/-- Descended algebra map on the genuine first-order quotient. -/
def coordinateQuotientEvaluation (i : σ) : quotient A σ 1 →ₐ[A] coordinateTarget A :=
  Ideal.Quotient.liftₐ ((variableIdeal A σ) ^ 2) (coordinateEvaluation A σ i)
    (coordinateEvaluation_kills_square A σ i)

@[simp] theorem coordinateQuotientEvaluation_mk (i : σ) (p : polynomial A σ) :
    coordinateQuotientEvaluation A σ i
      (Ideal.Quotient.mk ((variableIdeal A σ) ^ 2) p) = coordinateEvaluation A σ i p := rfl

/-- The restriction lands in the augmentation kernel; no global inverse is used. -/
theorem coordinateQuotientEvaluation_fst (i : σ) (x : object A σ 1) :
    (coordinateQuotientEvaluation A σ i (x : quotient A σ 1)).fst = 0 := by
  obtain ⟨p, rfl⟩ := mkIdeal_surjective A σ 1 x
  exact coordinateEvaluation_mem_augmentation A σ i p.property

/-- The second coordinate is multiplicative on the restricted ideal only. -/
def coordinateProjection (i : σ) :
    object A σ 1 →ₙₐ[A] VasiuSquareZeroModule.Carrier A where
  toFun x := (coordinateQuotientEvaluation A σ i (x : quotient A σ 1)).snd
  map_zero' := by simp
  map_add' x y := by
    change (coordinateQuotientEvaluation A σ i
      ((x : quotient A σ 1) + (y : quotient A σ 1))).snd = _
    simp only [map_add, Unitization.snd_add]
  map_smul' a x := by
    change (coordinateQuotientEvaluation A σ i (a • (x : quotient A σ 1))).snd = _
    simp only [map_smul, Unitization.snd_smul]
    rfl
  map_mul' x y := by
    change (coordinateQuotientEvaluation A σ i
      ((x : quotient A σ 1) * (y : quotient A σ 1))).snd = _
    simp only [map_mul, Unitization.snd_mul, coordinateQuotientEvaluation_fst,
      zero_smul, zero_add]

@[simp] theorem coordinateProjection_generator (i j : σ) :
    coordinateProjection A σ i (generator A σ j) =
      VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0) := by
  change (coordinateEvaluation A σ i (MvPolynomial.X j)).snd = _
  rw [coordinateEvaluation_X]
  rfl

/-- The projection-inclusion composite reads back the expected coordinate. -/
theorem coordinateProjection_coordinateInclusion (i j : σ) (a : A) :
    coordinateProjection A σ i
      (coordinateInclusion A σ j (VasiuSquareZeroModule.ofModule A a)) =
    a • VasiuSquareZeroModule.ofModule A (if i = j then 1 else 0) := by
  rw [coordinateInclusion_ofModule, map_smul, coordinateProjection_generator]

end VasiuICM.TruncatedPolynomialNilAlgebra
set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateTarget
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateTarget
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_X
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_X
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_mem_augmentation
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_mem_augmentation
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_kills_square
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateEvaluation_kills_square
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation_mk
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation_mk
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation_fst
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateQuotientEvaluation_fst
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection_generator
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection_generator
#check @VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection_coordinateInclusion
#print axioms VasiuICM.TruncatedPolynomialNilAlgebra.coordinateProjection_coordinateInclusion
