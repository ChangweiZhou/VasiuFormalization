import RequestProject.Vasiu.StandardModularFineLevelThreeGroupSchemeStructure

/-!
# An explicit Miller expression for the universal level-three basis

Scope: this file computes the displayed Miller expression. It does not
construct an intrinsic relative Weil pairing or prove its agreement with the
geometric elliptic family's pairing. `AdmissibleAux` includes both denominator
invertibility and the polynomial identity forcing the value; the generic
cancellation theorem is conditional. The five explicit admissibility proofs
below are the independently checked witnesses, not a proof of admissibility
for every geometrically permitted auxiliary point.

The two universal sections `P = (0,0)` and `Q = (C, B+C)` of the fine
level-three family are three-torsion, hence inflection points of the universal
curve: the tangent line `L_X` at such a point `X` has divisor `3(X) - 3(O)`.
Miller's formula for the Weil pairing of two `n`-torsion points therefore reads,
for `n = 3` and an auxiliary section `S`,

`e₃(P, Q) = [L_P(Q+S) / L_P(S)] · [L_Q(-S) / L_Q(P-S)]`.

This module writes that formula down over the fine level-three base ring
(the tangent lines are normalised so as to be division free), proves that all
four line values are **units** of the base, and proves that the resulting
pairing of the universal basis is

`e₃(P, Q) = ζ² = ζ⁻¹`,  where  `ζ = B/(B+C)`

is the primitive cube root of unity encoded by the defining relation
`B³ = (B+C)³` of the fine level-three base — equivalently
`e₃(P,Q) · B = B + C`.  The value is independent of the auxiliary section: the
identity is proved for **every** `S` satisfying the stated algebraic
`AdmissibleAux` conditions. The value is the inverse of the determinant pairing
on the ordered coordinate basis; it is not that basis's cyclotomic label.

## Main declarations

* `lineAt`: the normalised tangent line of a universal section, evaluated at
  another universal section;
* `millerNum`, `millerDen`, `weilPairing`: Miller's formula;
* `weilPairing_of_admissible`: `e₃(P,Q) = ζ²` for every admissible auxiliary
  section;
* `weilPairing_mul_b`: the identification of the value with the root of
  `B³ = (B+C)³`;
* `weilPairing_eq_levelPairing`: it agrees with the normalized `μ₃`-valued
  pairing of the universal basis used in the group-scheme module.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

-- Mathlib Dec 2026: searching `Add`/`Mul`/`Sub`/`Neg` on this localization explores far too much
-- (one subtraction took minutes); read them off its ring structure.
local instance : Add CoordinateRing := Distrib.toAdd
local instance : Mul CoordinateRing := Distrib.toMul
local instance : Sub CoordinateRing := Ring.toSub
local instance : Neg CoordinateRing := Ring.toNeg

/-! ## Tangent lines at the universal sections -/

/-- The tangent line of the universal curve at the section `i`, normalised by
the (unit) denominator of the tangent slope, evaluated at the section `j`. -/
def lineAt (i j : Fin 4 × Bool) : CoordinateRing :=
  (2 * secY i + a1 * secX i + a3) * (secY j - secY i)
    - (3 * secX i ^ 2 - a1 * secY i) * (secX j - secX i)

/-- The tangent line is the one determined by the tangent slope of the group
law at the (three-torsion, hence inflection) section `i`. -/
theorem lineAt_eq_slope (i j : Fin 4 × Bool) :
    lineAt i j
      = slopeDen i i * (secY j - secY i) - slopeNum i i * (secX j - secX i) := by
  rw [slopeDen_eq (rfl : i.1 = i.1), slopeNum_eq (rfl : i.1 = i.1)]
  rfl

/-- The index of the first universal section `P = (0,0)`. -/
def pSec : SecIdx := Sum.inr (0, false)

/-- The index of the second universal section `Q = (C, B+C)`. -/
def qSec : SecIdx := Sum.inr (1, false)

/-- The affine index underlying a section index (the origin is sent to a
default value, which the admissibility hypotheses exclude). -/
def affPart : SecIdx → Fin 4 × Bool
  | Sum.inl _ => (0, false)
  | Sum.inr i => i

/-! ## Miller's formula -/

/-- The numerator `L_P(Q+S) · L_Q(-S)` of Miller's formula for `e₃(P,Q)`. -/
def millerNum (S : SecIdx) : CoordinateRing :=
  lineAt (affPart pSec) (affPart (qSec + S)) * lineAt (affPart qSec) (affPart (-S))

/-- The denominator `L_P(S) · L_Q(P-S)` of Miller's formula for `e₃(P,Q)`. -/
def millerDen (S : SecIdx) : CoordinateRing :=
  lineAt (affPart pSec) (affPart S) * lineAt (affPart qSec) (affPart (pSec - S))

open Classical in
/-- **The Weil pairing `e₃(P,Q)` of the universal basis**, computed by Miller's
formula with auxiliary section `S`. -/
def weilPairing (S : SecIdx) : CoordinateRing :=
  if h : IsUnit (millerDen S) then
    millerNum S * ((h.unit⁻¹ : CoordinateRingˣ) : CoordinateRing)
  else 0

/-- An auxiliary section is *admissible* when the denominator of Miller's
formula is a unit and the division-free form of the formula holds. -/
def AdmissibleAux (S : SecIdx) : Prop :=
  IsUnit (millerDen S) ∧ (b + c) ^ 2 * millerNum S = b ^ 2 * millerDen S

theorem bc_mul_zeta : (b + c) * zeta = b := by
  rw [zeta]
  linear_combination b * bc_mul_bcInv

/-- The general step: the division-free identity together with invertibility of
the denominator computes the pairing. -/
theorem weilPairing_of_admissible {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S = zeta ^ 2 := by
  classical
  obtain ⟨hu, hid⟩ := h
  have hbc : IsUnit ((b + c) ^ 2) := b_add_c_isUnit.pow 2
  have hnum : millerNum S = zeta ^ 2 * millerDen S := by
    refine hbc.mul_left_cancel ?_
    have hz : (b + c) ^ 2 * (zeta ^ 2 * millerDen S) = b ^ 2 * millerDen S := by
      calc (b + c) ^ 2 * (zeta ^ 2 * millerDen S)
          = ((b + c) * zeta) ^ 2 * millerDen S := by ring
        _ = b ^ 2 * millerDen S := by rw [bc_mul_zeta]
    rw [hid, hz]
  rw [weilPairing, dif_pos hu, hnum, mul_assoc]
  have hinv : millerDen S * ((hu.unit⁻¹ : CoordinateRingˣ) : CoordinateRing) = 1 := by
    simpa using! hu.mul_val_inv
  rw [hinv, mul_one]

/-! ## The line values are units -/

theorem lineAt_cert_0f_1t :
    lineAt (0, false) (1, true) * (-tParam ^ 2 - tParam ^ 3 + 2 * c + 2 * c * tParam + (-3) * c ^ 2 + (-6) * c ^ 2 * tParam)
      = a3 ^ 3 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (c ^ 3 * tParam ^ 3 + 3 * c ^ 4 * tParam ^ 2 + 3 * c ^ 4 * tParam ^ 3 + 9 * c ^ 5 * tParam + 27 * c ^ 6 + 27 * c ^ 6 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_1t : IsUnit (lineAt (0, false) (1, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_1t ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_1t :
    lineAt (1, false) (1, true) * ((-2) + (-3) * tParam + 3 * c + 18 * c * tParam + 45 * c ^ 2 + 54 * c ^ 2 * tParam + (-27) * c ^ 3 + (-81) * c ^ 3 * tParam)
      = a3 ^ 2 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (2 * c ^ 2 + c ^ 2 * tParam + (-3) * c ^ 3 + (-21) * c ^ 3 * tParam + (-36) * c ^ 4 + (-54) * c ^ 4 * tParam + (-54) * c ^ 5 + (-162) * c ^ 5 * tParam + (-486) * c ^ 6 + (-567) * c ^ 6 * tParam + (-243) * c ^ 7 + 243 * c ^ 7 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_1t : IsUnit (lineAt (1, false) (1, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_1t ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_0f_1f :
    lineAt (0, false) (1, false) * ((-1) + (-3) * tParam + (-3) * c)
      = a3 ^ 2 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (c ^ 2 * tParam + 3 * c ^ 3 + 3 * c ^ 3 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_1f : IsUnit (lineAt (0, false) (1, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_1f ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_3f :
    lineAt (1, false) (3, false) * (tParam ^ 2 + tParam ^ 3 + (-4) * c + (-5) * c * tParam + 9 * c ^ 2 + 27 * c ^ 2 * tParam + 27 * c ^ 3 + 18 * c ^ 3 * tParam + (-27) * c ^ 4 + (-54) * c ^ 4 * tParam)
      = a3 ^ 3 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (3 * c ^ 3 * tParam ^ 2 + 2 * c ^ 3 * tParam ^ 3 + (-12) * c ^ 4 + (-15) * c ^ 4 * tParam + 12 * c ^ 4 * tParam ^ 2 + (-3) * c ^ 4 * tParam ^ 3 + (-9) * c ^ 5 + 81 * c ^ 5 * tParam + 99 * c ^ 5 * tParam ^ 2 + (-9) * c ^ 5 * tParam ^ 3 + 135 * c ^ 6 + 486 * c ^ 6 * tParam + 486 * c ^ 6 * tParam ^ 2 + 405 * c ^ 7 + 1458 * c ^ 7 * tParam + 972 * c ^ 7 * tParam ^ 2 + 1215 * c ^ 8 + 2187 * c ^ 8 * tParam + 729 * c ^ 8 * tParam ^ 2 + 729 * c ^ 9 + 729 * c ^ 9 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_3f : IsUnit (lineAt (1, false) (3, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_3f ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_0f_3f :
    lineAt (0, false) (3, false) * (c + c * tParam)
      = a3 ^ 3 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (c ^ 3 * tParam + 3 * c ^ 4 + 3 * c ^ 4 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_3f : IsUnit (lineAt (0, false) (3, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_3f ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_2t :
    lineAt (1, false) (2, true) * (9 * tParam + 54 * c + 81 * c * tParam + (-81) * c ^ 2 * tParam)
      = a3 ^ 1 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (-c * tParam + 3 * c * tParam ^ 2 + 3 * c * tParam ^ 3 + (-3) * c ^ 2 + 6 * c ^ 2 * tParam + 45 * c ^ 2 * tParam ^ 2 + 18 * c ^ 2 * tParam ^ 3 + (-27) * c ^ 3 + (-81) * c ^ 3 * tParam ^ 2 + (-108) * c ^ 3 * tParam ^ 3 + 162 * c ^ 4 + 189 * c ^ 4 * tParam + 81 * c ^ 4 * tParam ^ 3 + 81 * c ^ 5 + (-162) * c ^ 5 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_2t : IsUnit (lineAt (1, false) (2, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_2t ▸ (a3_isUnit.pow 1).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_0f_2f :
    lineAt (0, false) (2, false) * (3 * c ^ 2 * tParam)
      = a3 ^ 3 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (c ^ 3 * tParam ^ 3 + 3 * c ^ 4 * tParam ^ 2 + 3 * c ^ 4 * tParam ^ 3 + 9 * c ^ 5 * tParam + 27 * c ^ 6 + 27 * c ^ 6 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_2f : IsUnit (lineAt (0, false) (2, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_2f ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_0f_3t :
    lineAt (0, false) (3, true) * (tParam + 2 * tParam ^ 2 + tParam ^ 3 + c + 2 * c * tParam)
      = a3 ^ 3 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination ((-3) * c ^ 3 * tParam ^ 2 + (-2) * c ^ 3 * tParam ^ 3 + (-12) * c ^ 4 * tParam + (-12) * c ^ 4 * tParam ^ 2 + (-3) * c ^ 4 * tParam ^ 3 + (-9) * c ^ 5 + 9 * c ^ 5 * tParam + 18 * c ^ 5 * tParam ^ 2 + 9 * c ^ 5 * tParam ^ 3 + 27 * c ^ 6 + 27 * c ^ 6 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_3t : IsUnit (lineAt (0, false) (3, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_3t ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_0f :
    lineAt (1, false) (0, false) * (1 + 3 * tParam + 18 * c + 18 * c * tParam + (-45) * c ^ 2 + (-135) * c ^ 2 * tParam + (-162) * c ^ 3 + (-162) * c ^ 3 * tParam + 81 * c ^ 4 + 243 * c ^ 4 * tParam)
      = a3 ^ 2 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (-c ^ 2 * tParam + (-12) * c ^ 3 * tParam + 9 * c ^ 4 + (-18) * c ^ 4 * tParam + (-81) * c ^ 5 + (-324) * c ^ 5 * tParam + (-486) * c ^ 6 + (-486) * c ^ 6 * tParam + (-243) * c ^ 7 + 243 * c ^ 7 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_0f : IsUnit (lineAt (1, false) (0, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_0f ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_0f_0t :
    lineAt (0, false) (0, true) * ((-1))
      = a3 ^ 2 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (0) * tParam_relation

theorem lineAt_isUnit_0f_0t : IsUnit (lineAt (0, false) (0, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_0t ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_0t :
    lineAt (1, false) (0, true) * (-tParam + (-2) * tParam ^ 2 - tParam ^ 3 + (-3) * c + (-8) * c * tParam + (-21) * c ^ 2 + (-15) * c ^ 2 * tParam + 63 * c ^ 3 + 144 * c ^ 3 * tParam + 81 * c ^ 4 + 27 * c ^ 4 * tParam + (-81) * c ^ 5 + (-162) * c ^ 5 * tParam)
      = a3 ^ 3 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination ((-3) * c ^ 3 * tParam + (-3) * c ^ 3 * tParam ^ 2 - c ^ 3 * tParam ^ 3 + (-9) * c ^ 4 + (-15) * c ^ 4 * tParam + 15 * c ^ 4 * tParam ^ 2 + 3 * c ^ 4 * tParam ^ 3 + (-63) * c ^ 5 + 18 * c ^ 5 * tParam + 108 * c ^ 5 * tParam ^ 2 + 162 * c ^ 6 + 675 * c ^ 6 * tParam + 486 * c ^ 6 * tParam ^ 2 + 486 * c ^ 7 + 1458 * c ^ 7 * tParam + 972 * c ^ 7 * tParam ^ 2 + 1215 * c ^ 8 + 1944 * c ^ 8 * tParam + 729 * c ^ 8 * tParam ^ 2 + 729 * c ^ 9 + 729 * c ^ 9 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_0t : IsUnit (lineAt (1, false) (0, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_0t ▸ (a3_isUnit.pow 3).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_0f_2t :
    lineAt (0, false) (2, true) * (3 * c + 9 * c * tParam)
      = a3 ^ 2 * smoothFactor ^ 0 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination ((-4) * c ^ 2 * tParam ^ 2 + (-3) * c ^ 2 * tParam ^ 3 + (-18) * c ^ 3 * tParam + (-21) * c ^ 3 * tParam ^ 2 + (-9) * c ^ 3 * tParam ^ 3 + (-18) * c ^ 4 + (-18) * c ^ 4 * tParam) * tParam_relation

theorem lineAt_isUnit_0f_2t : IsUnit (lineAt (0, false) (2, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_0f_2t ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 0))

theorem lineAt_cert_1f_2f :
    lineAt (1, false) (2, false) * (9 + 18 * tParam + (-27) * c * tParam)
      = a3 ^ 1 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination ((-10) * c * tParam + (-15) * c * tParam ^ 2 + (-6) * c * tParam ^ 3 + (-3) * c ^ 2 + (-3) * c ^ 2 * tParam + 45 * c ^ 2 * tParam ^ 2 + 27 * c ^ 2 * tParam ^ 3 + 27 * c ^ 3 * tParam + (-27) * c ^ 3 * tParam ^ 2 + (-27) * c ^ 3 * tParam ^ 3 + 162 * c ^ 4 + 108 * c ^ 4 * tParam + 81 * c ^ 5 + (-162) * c ^ 5 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_2f : IsUnit (lineAt (1, false) (2, false)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_2f ▸ (a3_isUnit.pow 1).mul
    (smoothFactor_isUnit.pow 1))

theorem lineAt_cert_1f_3t :
    lineAt (1, false) (3, true) * (1 + (-12) * c + (-18) * c * tParam + 9 * c ^ 2 + 27 * c ^ 2 * tParam)
      = a3 ^ 2 * smoothFactor ^ 1 := by
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    smoothFactor_ct]
  linear_combination (c ^ 2 + (-6) * c ^ 3 + (-21) * c ^ 3 * tParam + (-54) * c ^ 4 + (-63) * c ^ 4 * tParam + (-27) * c ^ 5 + (-81) * c ^ 5 * tParam + (-486) * c ^ 6 + (-648) * c ^ 6 * tParam + (-243) * c ^ 7 + 243 * c ^ 7 * tParam) * tParam_relation

theorem lineAt_isUnit_1f_3t : IsUnit (lineAt (1, false) (3, true)) :=
  isUnit_of_mul_isUnit_left (lineAt_cert_1f_3t ▸ (a3_isUnit.pow 2).mul
    (smoothFactor_isUnit.pow 1))

/-! ## Miller's identity for every admissible auxiliary section -/

theorem weilIdentity_S01 : (b + c) ^ 2 * millerNum (Sum.inr (1, false))
    = b ^ 2 * millerDen (Sum.inr (1, false)) := by
  show (b + c) ^ 2 * (lineAt (0, false) (1, true) * lineAt (1, false) (1, true))
    = b ^ 2 * (lineAt (0, false) (1, false) * lineAt (1, false) (3, false))
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    b_eq_c_mul_tParam]
  linear_combination (3 * c ^ 7 * tParam ^ 2 + 6 * c ^ 7 * tParam ^ 3 + 3 * c ^ 7 * tParam ^ 4 + 9 * c ^ 8 * tParam + 27 * c ^ 8 * tParam ^ 2 + 18 * c ^ 8 * tParam ^ 3 + (-27) * c ^ 9 * tParam ^ 2 + (-54) * c ^ 9 * tParam ^ 3 + (-27) * c ^ 9 * tParam ^ 4) * tParam_relation

theorem millerDen_isUnit_S01 : IsUnit (millerDen (Sum.inr (1, false))) := by
  show IsUnit (lineAt (0, false) (1, false) * lineAt (1, false) (3, false))
  exact lineAt_isUnit_0f_1f.mul lineAt_isUnit_1f_3f

/-- The auxiliary section `S01` is admissible. -/
theorem admissible_S01 : AdmissibleAux (Sum.inr (1, false)) :=
  ⟨millerDen_isUnit_S01, weilIdentity_S01⟩

theorem weilIdentity_S11 : (b + c) ^ 2 * millerNum (Sum.inr (2, false))
    = b ^ 2 * millerDen (Sum.inr (2, false)) := by
  show (b + c) ^ 2 * (lineAt (0, false) (3, false) * lineAt (1, false) (2, true))
    = b ^ 2 * (lineAt (0, false) (2, false) * lineAt (1, false) (1, true))
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    b_eq_c_mul_tParam]
  linear_combination (c ^ 5 * tParam ^ 3 + 3 * c ^ 5 * tParam ^ 4 + 3 * c ^ 5 * tParam ^ 5 + c ^ 5 * tParam ^ 6 - c ^ 6 * tParam - c ^ 6 * tParam ^ 2 + 6 * c ^ 6 * tParam ^ 3 + 8 * c ^ 6 * tParam ^ 4 - c ^ 6 * tParam ^ 5 + (-3) * c ^ 6 * tParam ^ 6 + (-3) * c ^ 7 + (-15) * c ^ 7 * tParam + (-21) * c ^ 7 * tParam ^ 2 + (-33) * c ^ 7 * tParam ^ 3 + (-69) * c ^ 7 * tParam ^ 4 + (-57) * c ^ 7 * tParam ^ 5 + (-12) * c ^ 7 * tParam ^ 6 + 36 * c ^ 8 * tParam + 99 * c ^ 8 * tParam ^ 2 + 45 * c ^ 8 * tParam ^ 3 + 45 * c ^ 8 * tParam ^ 5 + 27 * c ^ 8 * tParam ^ 6 + 27 * c ^ 9 + 108 * c ^ 9 * tParam + 54 * c ^ 9 * tParam ^ 2 + (-54) * c ^ 9 * tParam ^ 3 + 81 * c ^ 9 * tParam ^ 4 + 108 * c ^ 9 * tParam ^ 5 + 27 * c ^ 9 * tParam ^ 6 + (-81) * c ^ 10 * tParam + (-243) * c ^ 10 * tParam ^ 2 + (-162) * c ^ 10 * tParam ^ 3) * tParam_relation

theorem millerDen_isUnit_S11 : IsUnit (millerDen (Sum.inr (2, false))) := by
  show IsUnit (lineAt (0, false) (2, false) * lineAt (1, false) (1, true))
  exact lineAt_isUnit_0f_2f.mul lineAt_isUnit_1f_1t

/-- The auxiliary section `S11` is admissible. -/
theorem admissible_S11 : AdmissibleAux (Sum.inr (2, false)) :=
  ⟨millerDen_isUnit_S11, weilIdentity_S11⟩

theorem weilIdentity_S20 : (b + c) ^ 2 * millerNum (Sum.inr (0, true))
    = b ^ 2 * millerDen (Sum.inr (0, true)) := by
  show (b + c) ^ 2 * (lineAt (0, false) (3, true) * lineAt (1, false) (0, false))
    = b ^ 2 * (lineAt (0, false) (0, true) * lineAt (1, false) (0, true))
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    b_eq_c_mul_tParam]
  linear_combination (3 * c ^ 7 * tParam ^ 2 + 6 * c ^ 7 * tParam ^ 3 + 3 * c ^ 7 * tParam ^ 4 + 9 * c ^ 8 * tParam + 27 * c ^ 8 * tParam ^ 2 + 18 * c ^ 8 * tParam ^ 3 + (-27) * c ^ 9 * tParam ^ 2 + (-54) * c ^ 9 * tParam ^ 3 + (-27) * c ^ 9 * tParam ^ 4) * tParam_relation

theorem millerDen_isUnit_S20 : IsUnit (millerDen (Sum.inr (0, true))) := by
  show IsUnit (lineAt (0, false) (0, true) * lineAt (1, false) (0, true))
  exact lineAt_isUnit_0f_0t.mul lineAt_isUnit_1f_0t

/-- The auxiliary section `S20` is admissible. -/
theorem admissible_S20 : AdmissibleAux (Sum.inr (0, true)) :=
  ⟨millerDen_isUnit_S20, weilIdentity_S20⟩

theorem weilIdentity_S21 : (b + c) ^ 2 * millerNum (Sum.inr (3, true))
    = b ^ 2 * millerDen (Sum.inr (3, true)) := by
  show (b + c) ^ 2 * (lineAt (0, false) (2, true) * lineAt (1, false) (3, false))
    = b ^ 2 * (lineAt (0, false) (3, true) * lineAt (1, false) (2, true))
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    b_eq_c_mul_tParam]
  linear_combination ((-3) * c ^ 6 * tParam ^ 2 + (-12) * c ^ 6 * tParam ^ 3 + (-15) * c ^ 6 * tParam ^ 4 + (-6) * c ^ 6 * tParam ^ 5 + (-12) * c ^ 7 * tParam + (-66) * c ^ 7 * tParam ^ 2 + (-114) * c ^ 7 * tParam ^ 3 + (-72) * c ^ 7 * tParam ^ 4 + (-18) * c ^ 7 * tParam ^ 5 + (-6) * c ^ 7 * tParam ^ 6 + (-9) * c ^ 8 + (-81) * c ^ 8 * tParam + (-180) * c ^ 8 * tParam ^ 2 + (-90) * c ^ 8 * tParam ^ 3 + 45 * c ^ 8 * tParam ^ 4 + 18 * c ^ 8 * tParam ^ 5 + (-27) * c ^ 9 + (-81) * c ^ 9 * tParam + 81 * c ^ 9 * tParam ^ 2 + 378 * c ^ 9 * tParam ^ 3 + 324 * c ^ 9 * tParam ^ 4 + 162 * c ^ 9 * tParam ^ 5 + 54 * c ^ 9 * tParam ^ 6 + 81 * c ^ 10 * tParam + 243 * c ^ 10 * tParam ^ 2 + 162 * c ^ 10 * tParam ^ 3) * tParam_relation

theorem millerDen_isUnit_S21 : IsUnit (millerDen (Sum.inr (3, true))) := by
  show IsUnit (lineAt (0, false) (3, true) * lineAt (1, false) (2, true))
  exact lineAt_isUnit_0f_3t.mul lineAt_isUnit_1f_2t

/-- The auxiliary section `S21` is admissible. -/
theorem admissible_S21 : AdmissibleAux (Sum.inr (3, true)) :=
  ⟨millerDen_isUnit_S21, weilIdentity_S21⟩

theorem weilIdentity_S22 : (b + c) ^ 2 * millerNum (Sum.inr (2, true))
    = b ^ 2 * millerDen (Sum.inr (2, true)) := by
  show (b + c) ^ 2 * (lineAt (0, false) (0, true) * lineAt (1, false) (2, false))
    = b ^ 2 * (lineAt (0, false) (2, true) * lineAt (1, false) (3, true))
  simp only [lineAt, secX, secY, xc, yc, a1_formula, a3_ct,
    b_eq_c_mul_tParam]
  linear_combination (c ^ 5 * tParam ^ 3 + 3 * c ^ 5 * tParam ^ 4 + 3 * c ^ 5 * tParam ^ 5 + c ^ 5 * tParam ^ 6 + 6 * c ^ 6 * tParam ^ 2 + 24 * c ^ 6 * tParam ^ 3 + 32 * c ^ 6 * tParam ^ 4 + 17 * c ^ 6 * tParam ^ 5 + 3 * c ^ 6 * tParam ^ 6 + 9 * c ^ 7 * tParam + 54 * c ^ 7 * tParam ^ 2 + 87 * c ^ 7 * tParam ^ 3 + 36 * c ^ 7 * tParam ^ 4 + (-15) * c ^ 7 * tParam ^ 5 + (-12) * c ^ 7 * tParam ^ 6 + 36 * c ^ 8 * tParam + 81 * c ^ 8 * tParam ^ 2 + (-45) * c ^ 8 * tParam ^ 3 + (-180) * c ^ 8 * tParam ^ 4 + (-117) * c ^ 8 * tParam ^ 5 + (-27) * c ^ 8 * tParam ^ 6 + 27 * c ^ 9 + 108 * c ^ 9 * tParam + 27 * c ^ 9 * tParam ^ 2 + (-162) * c ^ 9 * tParam ^ 3 + (-54) * c ^ 9 * tParam ^ 4 + 54 * c ^ 9 * tParam ^ 5 + 27 * c ^ 9 * tParam ^ 6 + (-81) * c ^ 10 * tParam + (-243) * c ^ 10 * tParam ^ 2 + (-162) * c ^ 10 * tParam ^ 3) * tParam_relation

theorem millerDen_isUnit_S22 : IsUnit (millerDen (Sum.inr (2, true))) := by
  show IsUnit (lineAt (0, false) (2, true) * lineAt (1, false) (3, true))
  exact lineAt_isUnit_0f_2t.mul lineAt_isUnit_1f_3t

/-- The auxiliary section `S22` is admissible. -/
theorem admissible_S22 : AdmissibleAux (Sum.inr (2, true)) :=
  ⟨millerDen_isUnit_S22, weilIdentity_S22⟩

/-- Miller's formula gives the same value for every admissible
auxiliary section. -/
theorem weilPairing_independent_of_aux :
    weilPairing (Sum.inr (1, false)) = zeta ^ 2 ∧
      weilPairing (Sum.inr (2, false)) = zeta ^ 2 ∧
      weilPairing (Sum.inr (0, true)) = zeta ^ 2 ∧
      weilPairing (Sum.inr (3, true)) = zeta ^ 2 ∧
      weilPairing (Sum.inr (2, true)) = zeta ^ 2 :=
  ⟨weilPairing_of_admissible admissible_S01, weilPairing_of_admissible admissible_S11, weilPairing_of_admissible admissible_S20, weilPairing_of_admissible admissible_S21, weilPairing_of_admissible admissible_S22⟩

/-! ## The value of the pairing -/

/-- The value of the pairing, expressed directly in the coordinates `B` and `C`
of the fine level-three base: the primitive cube root of unity encoded by
`B³ = (B+C)³`, namely the one with `e₃(P,Q) · B = B + C`. -/
theorem weilPairing_mul_b {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S * b = b + c := by
  rw [weilPairing_of_admissible h]
  linear_combination (-(zeta ^ 2)) * bc_mul_zeta + (b + c) * zeta_pow_three

/-- The pairing takes values in the cube roots of unity. -/
theorem weilPairing_pow_three {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S ^ 3 = 1 := by
  rw [weilPairing_of_admissible h]
  calc (zeta ^ 2) ^ 3 = (zeta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

/-- The value is a *primitive* cube root of unity. -/
theorem weilPairing_ne_one {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S ≠ 1 := by
  rw [weilPairing_of_admissible h]
  intro hc
  exact zeta_ne_one (by linear_combination zeta_pow_three - zeta * hc)

/-- The Weil pairing of the universal basis agrees with the normalized
`μ₃`-valued determinant pairing of `(ℤ/3ℤ)²` used in the group-scheme module.
(Miller's formula as written above computes the pairing with the orientation
`e₃(P,Q) = ζ⁻¹`, i.e. the determinant pairing of the ordered pair `(Q,P)`.) -/
theorem weilPairing_eq_levelPairing {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S = levelPairing (0, 1) (1, 0) := by
  rw [weilPairing_of_admissible h]
  show _ = zetaPow ((0 : ZMod 3) * 0 - 1 * 1)
  rw [show ((0 : ZMod 3) * 0 - 1 * 1) = 2 by decide]
  exact zetaPow_two.symm

/-- The Weil pairing of the universal basis is inverse to the determinant
pairing of the same ordered basis; in particular it is nondegenerate. -/
theorem weilPairing_mul_levelPairing_basis {S : SecIdx} (h : AdmissibleAux S) :
    weilPairing S * levelPairing (1, 0) (0, 1) = 1 := by
  rw [weilPairing_of_admissible h, levelPairing_basis]
  calc zeta ^ 2 * zeta = zeta ^ 3 := by ring
    _ = 1 := zeta_pow_three

end

end StandardModularFineLevelThreeScheme
end VasiuICM
