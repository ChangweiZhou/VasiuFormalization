import RequestProject.Vasiu.StandardModularFineLevelThreeZariskiDescent
import Mathlib.Algebra.DualNumber

/-!
# A marked level-three family over a non-reduced base

Every statement of the fine level-three moduli theory is proved over an
arbitrary commutative `ℚ`-algebra, so non-reduced bases are allowed; this module
exhibits an explicit **non-trivial first-order deformation**, which shows that
the moduli problem genuinely sees nilpotents and is not determined by the
reduction of the base.

Over the dual numbers `CoordinateRing[ε]` we take the parameter pair

`B + 3(B + C)² ε`,  `C + (3B² − 3(B + C)²) ε`,

check the level-three relation and the invertibility of the normalizing
denominator over that non-reduced ring, and obtain a point `epsPoint` of the
fixed fine level-three scheme with values in `CoordinateRing[ε]`.  It reduces to
the tautological point modulo `ε` but differs from the trivial lift, so the
marked level-three family it classifies is a deformation of the universal family
which is **not** isomorphic to the constant one.

## Main declarations

* `cube_rel_of_sq_zero`: the first-order criterion for the level-three relation
  along a square-zero direction, over an arbitrary commutative ring;
* `epsPoint`: the deformed point of the fixed scheme over `CoordinateRing[ε]`;
* `epsPoint_reduction`: it lifts the tautological point;
* `epsPoint_ne_trivial`: it is not the trivial lift;
* `epsMarked_not_markedIso`: the corresponding marked level-three family over
  the non-reduced base is not isomorphic to the constant deformation of the
  universal marked family.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve TrivSqZeroExt DualNumber

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-- **First-order form of the level-three relation.**  Along a square-zero
direction `n`, the relation `B³ = (B + C)³` holds for the deformed pair
`(x + u n, y + v n)` as soon as it holds for `(x, y)` and the derivative
condition `x²u = (x + y)²(u + v)` holds. -/
theorem cube_rel_of_sq_zero {D : Type*} [CommRing D] (x y u v n : D)
    (hn : n * n = 0) (hxy : x ^ 3 = (x + y) ^ 3)
    (huv : x ^ 2 * u = (x + y) ^ 2 * (u + v)) :
    (x + u * n) ^ 3 = ((x + u * n) + (y + v * n)) ^ 3 := by
  linear_combination hxy + (3 * n) * huv
    + (3 * x * u ^ 2 - 3 * (x + y) * (u + v) ^ 2 + n * (u ^ 3 - (u + v) ^ 3)) * hn

-- Dec 2 Mathlib: with all of Mathlib imported, the right self-action
-- `Module CoordinateRingᵐᵒᵖ CoordinateRing` that the dual numbers need was searched
-- through unrelated algebras until timeout; these are Mathlib's own instances, given once.
local instance (priority := high) coordinateRing_smulOpSelf :
    SMul CoordinateRingᵐᵒᵖ CoordinateRing :=
  Mul.toSMulMulOpposite CoordinateRing
local instance (priority := high) coordinateRing_moduleOpSelf :
    Module CoordinateRingᵐᵒᵖ CoordinateRing :=
  @Semiring.toOppositeModule CoordinateRing (CommSemiring.toSemiring)
local instance (priority := high) coordinateRing_isCentralScalarSelf :
    IsCentralScalar CoordinateRing CoordinateRing :=
  ⟨fun m x => mul_comm x m⟩
local instance (priority := high) coordinateRing_distribMulActionSelf' :
    DistribMulAction CoordinateRing CoordinateRing :=
  (@Semiring.toModule CoordinateRing (CommSemiring.toSemiring)).toDistribMulAction
local instance (priority := high) coordinateRing_distribMulActionOpSelf :
    DistribMulAction CoordinateRingᵐᵒᵖ CoordinateRing :=
  coordinateRing_moduleOpSelf.toDistribMulAction
local instance (priority := high) coordinateRing_smulCommClassOpSelf :
    SMulCommClass CoordinateRing CoordinateRingᵐᵒᵖ CoordinateRing :=
  ⟨fun r s x => (mul_assoc r x (MulOpposite.unop s)).symm⟩

/-- The dual numbers over the fine level-three coordinate ring: a non-reduced
`ℚ`-algebra. -/
abbrev DualCoord : Type := DualNumber CoordinateRing

/-- The structural embedding of the coordinate ring into the dual numbers. -/
abbrev dualInl : CoordinateRing →+* DualCoord :=
  TrivSqZeroExt.inlHom CoordinateRing CoordinateRing

/-- The tangent direction of the deformation in the `B` coordinate. -/
def epsUValue : CoordinateRing := 3 * (b + c) ^ 2

/-- The tangent direction of the deformation in the `C` coordinate. -/
def epsVValue : CoordinateRing := 3 * b ^ 2 - 3 * (b + c) ^ 2

/-- The deformed `B` parameter over the dual numbers. -/
def epsB : DualCoord := dualInl b + dualInl epsUValue * ε

/-- The deformed `C` parameter over the dual numbers. -/
def epsC : DualCoord := dualInl c + dualInl epsVValue * ε

theorem dualInl_fst (r : CoordinateRing) : (dualInl r).fst = r := rfl

theorem dualInl_snd (r : CoordinateRing) : (dualInl r).snd = 0 := rfl

theorem mul_eps_fst (r : CoordinateRing) : (dualInl r * ε).fst = 0 := by
  rw [TrivSqZeroExt.fst_mul, dualInl_fst, DualNumber.fst_eps, mul_zero]

theorem mul_eps_snd (r : CoordinateRing) : (dualInl r * ε).snd = r := by
  rw [TrivSqZeroExt.snd_mul, dualInl_fst, dualInl_snd, DualNumber.fst_eps,
    DualNumber.snd_eps, smul_eq_mul, mul_one, smul_zero, add_zero]

@[simp] theorem epsB_fst : epsB.fst = b := by
  rw [epsB, TrivSqZeroExt.fst_add, dualInl_fst, mul_eps_fst, add_zero]

@[simp] theorem epsC_fst : epsC.fst = c := by
  rw [epsC, TrivSqZeroExt.fst_add, dualInl_fst, mul_eps_fst, add_zero]

@[simp] theorem epsB_snd : epsB.snd = epsUValue := by
  rw [epsB, TrivSqZeroExt.snd_add, dualInl_snd, mul_eps_snd, zero_add]

-- Mathlib v4.31: elaborating the dual-number statements here is slow.
set_option maxHeartbeats 10000000 in
/-- **The level-three relation holds for the deformed parameters.** -/
theorem epsB_cube : epsB ^ 3 = (epsB + epsC) ^ 3 := by
  have hn : (ε : DualCoord) * ε = 0 := DualNumber.eps_mul_eps
  -- Mathlib v4.31: rewriting through the bundled hom `dualInl` times out; use the
  -- `TrivSqZeroExt.inl` lemmas instead.
  have hxy : dualInl b ^ 3 = (dualInl b + dualInl c) ^ 3 := by
    show TrivSqZeroExt.inl b ^ 3 = (TrivSqZeroExt.inl b + TrivSqZeroExt.inl c) ^ 3
    rw [← TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_pow,
      coordinate_relation]
  have huv : dualInl b ^ 2 * dualInl epsUValue
      = (dualInl b + dualInl c) ^ 2 * (dualInl epsUValue + dualInl epsVValue) := by
    have h : b ^ 2 * epsUValue = (b + c) ^ 2 * (epsUValue + epsVValue) := by
      simp only [epsUValue, epsVValue]
      ring
    have h' := congrArg (TrivSqZeroExt.inl (M := CoordinateRing)) h
    rw [TrivSqZeroExt.inl_mul, TrivSqZeroExt.inl_mul, ← TrivSqZeroExt.inl_pow,
      ← TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_add, TrivSqZeroExt.inl_add] at h'
    exact h'
  exact cube_rel_of_sq_zero _ _ _ _ _ hn hxy huv

/-- **The normalizing denominator stays invertible over the non-reduced base.**
An element of the dual numbers is a unit exactly when its reduction is, and the
reduction of the deformed denominator is the tautological one. -/
theorem epsDenominator_isUnit : IsUnit (ringParamDenominator epsB epsC) := by
  refine TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ?_
  have hmap : (TrivSqZeroExt.fstHom ℚ CoordinateRing CoordinateRing)
        (ringParamDenominator epsB epsC)
      = ringParamDenominator epsB.fst epsC.fst := by
    simp only [ringParamDenominator, ringParamA3, ringParamSmoothFactor, map_mul, map_sub,
      map_neg, map_pow, map_ofNat, map_one]
    rfl
  have hfst : (ringParamDenominator epsB epsC).fst = ringParamDenominator b c := by
    have h : (ringParamDenominator epsB epsC).fst
        = (TrivSqZeroExt.fstHom ℚ CoordinateRing CoordinateRing)
            (ringParamDenominator epsB epsC) := rfl
    rw [h, hmap, epsB_fst, epsC_fst]
  rw [hfst]
  simpa using! point_paramDen_isUnit (AlgHom.id ℚ CoordinateRing)

/-- **The deformed point of the fixed fine level-three scheme**, with values in
the non-reduced ring `CoordinateRing[ε]`. -/
def epsPoint : CoordinateRing →ₐ[ℚ] DualCoord :=
  ringParamPoint epsB_cube epsDenominator_isUnit

/-- The trivial lift of the tautological point to the dual numbers. -/
def trivialPoint : CoordinateRing →ₐ[ℚ] DualCoord :=
  TrivSqZeroExt.inlAlgHom ℚ CoordinateRing CoordinateRing

@[simp] theorem epsPoint_b : epsPoint b = epsB :=
  ringParamPoint_b epsB_cube epsDenominator_isUnit

@[simp] theorem epsPoint_c : epsPoint c = epsC :=
  ringParamPoint_c epsB_cube epsDenominator_isUnit

@[simp] theorem trivialPoint_apply (r : CoordinateRing) : trivialPoint r = dualInl r := rfl

/-- **The deformed point reduces to the tautological point**: composing it with
the reduction `CoordinateRing[ε] → CoordinateRing` gives the identity. -/
theorem epsPoint_reduction :
    (TrivSqZeroExt.fstHom ℚ CoordinateRing CoordinateRing).comp epsPoint
      = AlgHom.id ℚ CoordinateRing := by
  refine coordinateRing_algHom_ext _ _ ?_ ?_
  · show (epsPoint b).fst = b
    rw [epsPoint_b, epsB_fst]
  · show (epsPoint c).fst = c
    rw [epsPoint_c, epsC_fst]

/-- **The deformation is non-trivial.**  The deformed point is not the trivial
lift of the tautological point, because its `ε`-component `3(B + C)²` is a unit,
hence nonzero. -/
theorem epsPoint_ne_trivial : epsPoint ≠ trivialPoint := by
  intro h
  have hb : epsB = dualInl b := by
    have hbb := DFunLike.congr_fun h b
    rwa [epsPoint_b, trivialPoint_apply] at hbb
  have hsnd : epsUValue = 0 := by
    have h2 := congrArg TrivSqZeroExt.snd hb
    rwa [epsB_snd, dualInl_snd] at h2
  have hunit : IsUnit epsUValue :=
    (three_isUnit.mul (b_add_c_isUnit.pow 2) : IsUnit (3 * (b + c) ^ 2))
  exact hunit.ne_zero hsnd

/-- The marked level-three family over the non-reduced base classified by the
deformed point. -/
def epsMarked : MarkedLevelThree DualCoord :=
  universalMarked.mapData (epsPoint : CoordinateRing →+* DualCoord)

/-- The constant deformation of the universal marked family. -/
def trivialMarked : MarkedLevelThree DualCoord :=
  universalMarked.mapData (trivialPoint : CoordinateRing →+* DualCoord)

/-- **A non-trivial first-order deformation of the universal marked family.**
The marked level-three family over the non-reduced base `CoordinateRing[ε]`
classified by the deformed point is not isomorphic to the constant deformation
of the universal marked family, although the two agree modulo `ε`.  So the
moduli problem is sensitive to nilpotents in the base. -/
theorem epsMarked_not_markedIso : ¬ MarkedIso epsMarked trivialMarked := by
  intro h
  refine epsPoint_ne_trivial ?_
  have h1 : classify epsMarked = epsPoint := classify_universalMarked_mapData epsPoint
  have h2 : classify trivialMarked = trivialPoint := classify_universalMarked_mapData trivialPoint
  rw [← h1, ← h2]
  exact classify_eq_of_markedIso h

end

end StandardModularFineLevelThreeScheme
end VasiuICM
