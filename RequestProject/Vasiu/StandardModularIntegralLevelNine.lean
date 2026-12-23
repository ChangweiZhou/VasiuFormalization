import RequestProject.Vasiu.StandardModularIntegralUniversalCurve
import RequestProject.Vasiu.StandardModularLevelNineStructure
import RequestProject.Foundations.CubeRootExtension

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The explicit cover `Y(9) → Y(3)` over the integral level-three model

Iteration 2, track B (`docs/ITERATION_02_LOG.md`), the end-to-end artifact requested by the
external review of `1f86c93`.

Let `A = CoordinateRing R` be the integral level-three coordinate ring (any base ring `R`), with
its universal curve `E` (`StandardModularIntegralUniversalCurve`) and level-three basis
`T = (0, 0)`, `Q₀ = (C, B + C)`.  In `A`, `3` is a unit and `ω = -(3B + 2C)/C` is a primitive
cube root of unity (`hw`, `three_isUnit`).

* **The scheme.**  `LevelNine R = LP ⊗_A LQ`, where `LP`, `LQ` are two-step cube-root extensions
  of `A` by the units `κ_u(P), κ_v(P)` and `κ_u(Q), κ_v(Q)` (four cube roots in all).  It is finite and free over `A`
  (`levelNine_finite`, `levelNine_free`), **étale** (`levelNine_etale`), and the map on prime
  spectra is **surjective** (`levelNine_comap_surjective`) — each proved directly, not from a
  moduli interpretation.
* **The universal family and marking.**  The base-changed universal curve carries the explicit
  points `P` over `LP` and `Q` over `LQ`, hence over `LevelNine R` (`markingP_onCurve`,
  `markingQ_onCurve`: Weierstrass equations in the rings themselves).
* **The fibres (fibrewise modular interpretation).**  For every field-valued point `ψ` of
  `LevelNine R`, `3P = T`, `3Q = Q₀` and `P, Q` are independent of order nine
  (`fibre_levelNine`).  This is not a comparison with the Shimura variety at level `K(9)`;
  that bridge belongs to K-CERT.  For every algebraically closed
  point `φ` of `A`, the points of `LevelNine R` over `φ` correspond bijectively to the
  level-nine structures `(P, Q)` lifting `(T, Q₀)`: every lift is the marking of a point over `φ`
  (`every_lift_realised`), and distinct cube-root data give distinct lifts
  (`PRoots.point_injective`); see also `FieldParams.levelNineLifts_bijective`.

Not claimed: representability of the level-nine moduli functor over arbitrary bases.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 400000
-- Mathlib v4.34: these proofs need more room again.
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

attribute [local instance] MvPolynomial.algebraMvPolynomial

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm StandardModularIntegralLevelThree

/-! ## Constants in an arbitrary commutative ring -/

section Ring

variable {S : Type*} [CommRing S] {w c : S} (hw : w ^ 2 + w + 1 = 0)
include hw

theorem zpow_evalR (a : ZW) : ∀ n, (zpow a n).eval w c = (a.eval w c) ^ n
  | 0 => by simp [zpow, zc_eval]
  | n + 1 => by rw [zpow, ZW.eval_mul _ hw, zpow_evalR a n, pow_succ]

theorem kuP_evalR : kuP.eval w c = (w - 1) * c ^ 2 := by
  simp only [kuP, ZW.eval_mul _ hw, ZW.eval_add, zpow_evalR hw, zc_eval]
  simp [zW, zC, ZW.eval]; ring
theorem kvP_evalR : kvP.eval w c = -9 * w * c ^ 2 * (3 * c + w ^ 2) ^ 2 := by
  simp only [kvP, zE, ZW.eval_mul _ hw, ZW.eval_add, zpow_evalR hw, zc_eval]
  simp [zW, zC, ZW.eval]; ring
theorem kuQ_evalR : kuQ.eval w c = 9 * (w + 2) * c * (3 * c - w) := by
  simp only [kuQ, zF, ZW.eval_mul _ hw, ZW.eval_add, ZW.eval_neg, zc_eval]
  simp [zW, zC, ZW.eval]; ring
theorem kvQ_evalR : kvQ.eval w c = 9 * (w - 1) * c := by
  simp only [kvQ, ZW.eval_mul _ hw, ZW.eval_add, zc_eval]
  simp [zW, zC, ZW.eval]; ring
theorem zLam_evalR : zLam.eval w c = 27 * c * (3 * c + w ^ 2) := by
  simp only [zLam, zE, ZW.eval_mul _ hw, ZW.eval_add, zc_eval]
  simp [zW, zC, ZW.eval]; ring
theorem zA1_evalR : zA1.eval w c = 27 * c * (3 * c + w ^ 2) * (3 * c - 1) := by
  simp only [zA1, ZW.eval_mul _ hw, ZW.eval_add, zLam_evalR hw, zc_eval]
  simp [zC, ZW.eval]; ring
theorem zA3_evalR : zA3.eval w c = (27 * c * (3 * c + w ^ 2)) ^ 3 * (w - 1) * c ^ 2 +
    6561 * c ^ 3 * (3 * c + w ^ 2) ^ 3 * (w + 2) * c := by
  simp only [zA3, zLam3d3, zE, ZW.eval_mul _ hw, ZW.eval_add, zpow_evalR hw, zLam_evalR hw,
    zc_eval]
  simp [zW, zC, ZW.eval]; ring

end Ring

/-! ## Level-three parameters in the integral coordinate ring -/

variable (R : Type) [CommRing R]

local notation "A" => CoordinateRing R
local notation "b" => bCoord R
local notation "c" => cCoord R

theorem c_isUnit : IsUnit c := by
  have h := denominator_isUnit R
  simp only [denominatorBase, map_mul] at h
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)

/-- The inverse of `C`. -/
def ci : A := ↑(c_isUnit R).unit⁻¹

theorem c_mul_ci : c * ci R = 1 := (c_isUnit R).mul_val_inv

theorem isUnit_of_mul' {x y : A} (h : x * y = 1) : IsUnit x :=
  ⟨⟨x, y, h, by rw [mul_comm]; exact h⟩, rfl⟩

theorem quad : 3 * b ^ 2 + 3 * b * c + c ^ 2 = 0 := by
  linear_combination (-(ci R)) * coord_relation R -
    (3 * b ^ 2 + 3 * b * c + c ^ 2) * c_mul_ci R

/-- **A primitive cube root of unity**: `ω = -(3B + 2C)/C`. -/
def w : A := -(3 * b + 2 * c) * ci R

/-- The inverse of `3`: `-B(B + C)/C²`. -/
def i3 : A := -b * (b + c) * ci R ^ 2

theorem hw : w R ^ 2 + w R + 1 = 0 := by
  unfold w
  linear_combination (3 * ci R ^ 2) * quad R + (3 * b * ci R + c * ci R - 1) * c_mul_ci R

theorem three_mul_i3 : 3 * i3 R = 1 := by
  unfold i3
  linear_combination (-(ci R) ^ 2) * quad R + (c * ci R + 1) * c_mul_ci R

theorem three_isUnit : IsUnit (3 : A) := isUnit_of_mul' R (three_mul_i3 R)

theorem a3_mul_w_sub_one : a3Coord R * (w R - 1) = -(c * w R * (3 * c + w R ^ 2)) := by
  rw [a3Coord_formula]; unfold w
  linear_combination (-(ci R) * (9 * b * c * ci R ^ 2 + 9 * c ^ 2 * ci R ^ 2 - 3 * c - 1)) *
      quad R + (-3 * b * c - b + c ^ 3 * ci R ^ 2 + c ^ 2 * ci R - 3 * c ^ 2) * c_mul_ci R

theorem smooth_eq : a1Coord R ^ 3 - 27 * a3Coord R = (3 * c - w R) ^ 3 := by
  rw [a1Coord_formula, a3Coord_formula]; unfold w
  linear_combination (-9 * ci R ^ 2 * (b * ci R + c * ci R + 3 * c)) * quad R +
    (-27 * b * c * ci R - 81 * b * c - 27 * b + c ^ 2 * ci R ^ 2 - 9 * c ^ 2 * ci R
      - 54 * c ^ 2 + c * ci R - 9 * c + 1) * c_mul_ci R

theorem a3_form : a3Coord R = (w R - 1) * c ^ 2 + (w R + 2) * c * i3 R := by
  have key : 3 * (a3Coord R - ((w R - 1) * c ^ 2 + (w R + 2) * c * i3 R)) = 0 := by
    rw [a3Coord_formula]; unfold w i3
    linear_combination (-c * ci R ^ 2 * (3 * b * ci R + 2 * c * ci R - 2)) * quad R +
      (3 * b * c ^ 2 * ci R ^ 2 + 3 * b * c * ci R + 9 * b * c + 3 * b + 2 * c ^ 3 * ci R ^ 2
        + 6 * c ^ 2) * c_mul_ci R
  linear_combination i3 R * key -
    (a3Coord R - ((w R - 1) * c ^ 2 + (w R + 2) * c * i3 R)) * three_mul_i3 R

theorem y_form : b + c = (1 - w R) * c * i3 R := by
  have key : 3 * ((b + c) - (1 - w R) * c * i3 R) = 0 := by
    unfold w i3
    linear_combination (c * ci R ^ 2 * (3 * b * ci R + 2 * c * ci R + 1)) * quad R -
      (3 * b * c ^ 2 * ci R ^ 2 + 3 * b * c * ci R + 3 * b + 2 * c ^ 3 * ci R ^ 2
        + 3 * c ^ 2 * ci R + 3 * c) * c_mul_ci R
  linear_combination i3 R * key - ((b + c) - (1 - w R) * c * i3 R) * three_mul_i3 R

theorem w_isUnit : IsUnit (w R) :=
  isUnit_of_mul' R (y := (w R ^ 2)) (by linear_combination (w R - 1) * hw R)

theorem w_sub_one_isUnit : IsUnit (w R - 1) :=
  isUnit_of_mul' R (y := ((w R ^ 2 - 1) * i3 R)) (by linear_combination ((w R - 2) * i3 R) * hw R + three_mul_i3 R)

theorem w_add_two_isUnit : IsUnit (w R + 2) :=
  isUnit_of_mul' R (y := ((w R ^ 2 + 2) * i3 R)) (by linear_combination ((w R + 1) * i3 R) * hw R + three_mul_i3 R)

theorem e_isUnit : IsUnit (3 * c + w R ^ 2) := by
  have h : IsUnit (-(c * w R * (3 * c + w R ^ 2))) := by
    rw [← a3_mul_w_sub_one]; exact (a3Coord_isUnit R).mul (w_sub_one_isUnit R)
  exact isUnit_of_mul_isUnit_right (IsUnit.neg_iff _ |>.mp h)

theorem f_isUnit : IsUnit (3 * c - w R) := by
  have h := smoothFactor_isUnit R
  rw [smooth_eq, pow_three] at h
  exact isUnit_of_mul_isUnit_left h

theorem nine_isUnit : IsUnit (9 : A) := by
  rw [show (9 : A) = 3 * 3 by norm_num]; exact (three_isUnit R).mul (three_isUnit R)

theorem kuP_isUnit : IsUnit (kuP.eval (w R) c) := by
  rw [kuP_evalR (hw R)]; exact (w_sub_one_isUnit R).mul ((c_isUnit R).pow 2)
theorem kvP_isUnit : IsUnit (kvP.eval (w R) c) := by
  rw [kvP_evalR (hw R), show (-9 : A) = -1 * 9 by ring]
  exact (((isUnit_one.neg.mul (nine_isUnit R)).mul (w_isUnit R)).mul ((c_isUnit R).pow 2)).mul
    ((e_isUnit R).pow 2)
theorem kuQ_isUnit : IsUnit (kuQ.eval (w R) c) := by
  rw [kuQ_evalR (hw R)]
  exact (((nine_isUnit R).mul (w_add_two_isUnit R)).mul (c_isUnit R)).mul (f_isUnit R)
theorem kvQ_isUnit : IsUnit (kvQ.eval (w R) c) := by
  rw [kvQ_evalR (hw R)]
  exact ((nine_isUnit R).mul (w_sub_one_isUnit R)).mul (c_isUnit R)


/-! ## The level-nine algebra -/

/-- `A[u]/(u³ - κ_u(P))`. -/
abbrev LP1 : Type := CubeRootExtension.Ext (kuP.eval (w R) c)
/-- `A[u, v]/(u³ - κ_u(P), v³ - κ_v(P))`: the trisections of `T`. -/
abbrev LP : Type := CubeRootExtension.Ext (algebraMap A (LP1 R) (kvP.eval (w R) c))
/-- `A[u]/(u³ - κ_u(Q))`. -/
abbrev LQ1 : Type := CubeRootExtension.Ext (kuQ.eval (w R) c)
/-- `A[u, v]/(u³ - κ_u(Q), v³ - κ_v(Q))`: the trisections of `Q₀`. -/
abbrev LQ : Type := CubeRootExtension.Ext (algebraMap A (LQ1 R) (kvQ.eval (w R) c))
/-- **The level-nine algebra** `LP ⊗_A LQ` (four cube roots). -/
abbrev LevelNine : Type := TensorProduct A (LP R) (LQ R)

theorem three_isUnit_map {B : Type*} [CommRing B] [Algebra A B] : IsUnit (3 : B) := by
  have h := (three_isUnit R).map (algebraMap A B)
  rwa [map_ofNat] at h

instance etaleP1 : Algebra.Etale A (LP1 R) := by
  exact CubeRootExtension.etale _ (three_isUnit R) (kuP_isUnit R)
instance etaleP2 : Algebra.Etale (LP1 R) (LP R) := by
  exact CubeRootExtension.etale _ (three_isUnit_map R) ((kvP_isUnit R).map _)
instance etaleQ1 : Algebra.Etale A (LQ1 R) := by
  exact CubeRootExtension.etale _ (three_isUnit R) (kuQ_isUnit R)
instance etaleQ2 : Algebra.Etale (LQ1 R) (LQ R) := by
  exact CubeRootExtension.etale _ (three_isUnit_map R) ((kvQ_isUnit R).map _)
instance etaleP : Algebra.Etale A (LP R) := Algebra.Etale.comp A (LP1 R) (LP R)
instance etaleQ : Algebra.Etale A (LQ R) := Algebra.Etale.comp A (LQ1 R) (LQ R)

/-- **`Y(9) → Y(3)` is étale.** -/
theorem levelNine_etale : Algebra.Etale A (LevelNine R) :=
  Algebra.Etale.comp A (LP R) (LevelNine R)

instance finiteP : Module.Finite A (LP R) := Module.Finite.trans (LP1 R) (LP R)
instance finiteQ : Module.Finite A (LQ R) := Module.Finite.trans (LQ1 R) (LQ R)
instance freeP : Module.Free A (LP R) := Module.Free.trans (S := LP1 R)
instance freeQ : Module.Free A (LQ R) := Module.Free.trans (S := LQ1 R)

/-- **`Y(9) → Y(3)` is finite.** -/
theorem levelNine_finite : Module.Finite A (LevelNine R) := Module.Finite.trans (LP R) _

/-- **`Y(9) → Y(3)` is free** (of rank `81`). -/
theorem levelNine_free : Module.Free A (LevelNine R) := Module.Free.trans (S := LP R)

theorem comap_surjective_two {B₁ : Type} [CommRing B₁] (κ₁ : A) (κ₂ : CubeRootExtension.Ext κ₁) :
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap A (CubeRootExtension.Ext κ₂))) := by
  rw [IsScalarTower.algebraMap_eq A (CubeRootExtension.Ext κ₁) (CubeRootExtension.Ext κ₂),
    PrimeSpectrum.comap_comp]
  exact (CubeRootExtension.comap_surjective _).comp (CubeRootExtension.comap_surjective _)

/-- **`Y(9) → Y(3)` is surjective**, proved directly (faithful flatness of each step). -/
theorem levelNine_comap_surjective :
    Function.Surjective (PrimeSpectrum.comap (algebraMap A (LevelNine R))) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro x; exact (IsEmpty.false x).elim
  haveI : Nontrivial (LQ R) := by
    obtain ⟨q, hq⟩ := comap_surjective_two (B₁ := A) R (kuQ.eval (w R) c)
      (algebraMap A (LQ1 R) (kvQ.eval (w R) c)) (Classical.arbitrary _)
    exact ⟨⟨0, 1, fun h => q.isPrime.ne_top (by
      rw [Ideal.eq_top_iff_one, ← h]; exact Ideal.zero_mem _)⟩⟩
  haveI : Module.FaithfullyFlat A (LQ R) := inferInstance
  rw [IsScalarTower.algebraMap_eq A (LP R) (LevelNine R), PrimeSpectrum.comap_comp]
  exact (comap_surjective_two (B₁ := A) R _ _).comp
    PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-! ## The universal marking -/

local notation "ι" => algebraMap A (LevelNine R)

/-- The cube roots for `P`, in `LP`. -/
def uP : LP R := algebraMap (LP1 R) (LP R) (CubeRootExtension.root _)
def vP : LP R := CubeRootExtension.root _
/-- The cube roots for `Q`, in `LQ`. -/
def uQ : LQ R := algebraMap (LQ1 R) (LQ R) (CubeRootExtension.root _)
def vQ : LQ R := CubeRootExtension.root _

theorem hwMap {B : Type*} [CommRing B] [Algebra A B] :
    algebraMap A B (w R) ^ 2 + algebraMap A B (w R) + 1 = 0 := by
  rw [← map_pow, ← map_one (algebraMap A B), ← map_add, ← map_add, hw, map_zero]

theorem uP_cube : uP R ^ 3 = kuP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) := by
  rw [uP, ← map_pow, CubeRootExtension.root_pow, ← IsScalarTower.algebraMap_apply, ZW.eval_map]
theorem vP_cube : vP R ^ 3 = kvP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) := by
  rw [vP, CubeRootExtension.root_pow, ← IsScalarTower.algebraMap_apply, ZW.eval_map]
theorem uQ_cube : uQ R ^ 3 = kuQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) := by
  rw [uQ, ← map_pow, CubeRootExtension.root_pow, ← IsScalarTower.algebraMap_apply, ZW.eval_map]
theorem vQ_cube : vQ R ^ 3 = kvQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) := by
  rw [vQ, CubeRootExtension.root_pow, ← IsScalarTower.algebraMap_apply, ZW.eval_map]

/-- `λ = 27 c e` is a unit. -/
theorem lam_isUnit : IsUnit (27 * c * (3 * c + w R ^ 2)) := by
  rw [show (27 : A) = 3 * 3 * 3 by norm_num]
  exact ((((three_isUnit R).mul (three_isUnit R)).mul (three_isUnit R)).mul (c_isUnit R)).mul
    (e_isUnit R)

/-- `λ⁻¹`. -/
def lamInv : A := ↑(lam_isUnit R).unit⁻¹

theorem lam_mul_lamInv : 27 * c * (3 * c + w R ^ 2) * lamInv R = 1 :=
  (lam_isUnit R).mul_val_inv

theorem scaled_equation {S : Type*} [CommRing S] (a1 a3 lam li X Y : S) (hl : lam * li = 1)
    (h : Y * Y + lam * a1 * X * Y + lam ^ 3 * a3 * Y = X * X * X) :
    (Y * li ^ 3) ^ 2 + a1 * (X * li ^ 2) * (Y * li ^ 3) + a3 * (Y * li ^ 3) =
      (X * li ^ 2) ^ 3 := by
  linear_combination li ^ 6 * h + (-(a1 * X * Y * li ^ 5) - a3 * Y * li ^ 3 * (1 + lam * li +
    lam ^ 2 * li ^ 2)) * hl

theorem lam_a3 : (27 * c * (3 * c + w R ^ 2)) ^ 3 * a3Coord R =
    (27 * c * (3 * c + w R ^ 2)) ^ 3 * (w R - 1) * c ^ 2 +
      6561 * c ^ 3 * (3 * c + w R ^ 2) ^ 3 * (w R + 2) * c := by
  rw [a3_form]
  linear_combination (6561 * c ^ 3 * (3 * c + w R ^ 2) ^ 3 * (w R + 2) * c) * three_mul_i3 R

/-- The universal curve over an `A`-algebra. -/
def curveOver (B : Type*) [CommRing B] [Algebra A B] : WeierstrassCurve B :=
  (universalCurve R).map (algebraMap A B)

/-- Generic scaled marking over an `A`-algebra with cube roots. -/
theorem marking_onCurve {B : Type*} [CommRing B] [Algebra A B] (X Y : B)
    (h : Y * Y + zA1.eval (algebraMap A B (w R)) (algebraMap A B c) * X * Y +
      zA3.eval (algebraMap A B (w R)) (algebraMap A B c) * Y = X * X * X) :
    (curveOver R B).toAffine.Equation (X * algebraMap A B (lamInv R) ^ 2)
      (Y * algebraMap A B (lamInv R) ^ 3) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  rw [zA1_evalR (hwMap R), zA3_evalR (hwMap R)] at h
  have hl : algebraMap A B (27 * c * (3 * c + w R ^ 2)) * algebraMap A B (lamInv R) = 1 := by
    rw [← map_mul, lam_mul_lamInv, map_one]
  have e3 := congrArg (algebraMap A B) (lam_a3 R)
  have key := scaled_equation (algebraMap A B (a1Coord R)) (algebraMap A B (a3Coord R)) _ _ X Y hl
    (by
      rw [a1Coord_formula]
      simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, map_one] at e3 ⊢
      linear_combination h + Y * e3)
  simp only [curveOver, universalCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero]
  linear_combination key

/-- **The universal point `P` over `LP`** (hence over `Y(9)`), with `3P = T` fibrewise. -/
theorem markingP_onCurve : (curveOver R (LP R)).toAffine.Equation
    (XP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) (uP R) (vP R) *
      algebraMap A (LP R) (lamInv R) ^ 2)
    (YP.eval (algebraMap A (LP R) (w R)) (algebraMap A (LP R) c) (uP R) (vP R) *
      algebraMap A (LP R) (lamInv R) ^ 3) :=
  marking_onCurve R _ _ (P_onCurve (hwMap R) (uP_cube R) (vP_cube R))

/-- **The universal point `Q` over `LQ`**, with `3Q = Q₀` fibrewise. -/
theorem markingQ_onCurve : (curveOver R (LQ R)).toAffine.Equation
    (XQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) (uQ R) (vQ R) *
      algebraMap A (LQ R) (lamInv R) ^ 2)
    (YQ.eval (algebraMap A (LQ R) (w R)) (algebraMap A (LQ R) c) (uQ R) (vQ R) *
      algebraMap A (LQ R) (lamInv R) ^ 3) :=
  marking_onCurve R _ _ (Q_onCurve (hwMap R) (uQ_cube R) (vQ_cube R))

/-! ## Field-valued points -/

theorem lift_algebraMap {S T : Type*} [CommRing S] [CommRing T] {g : Polynomial S}
    (i : S →+* T) (a : T) (h : g.eval₂ i a = 0) (x : S) :
    AdjoinRoot.lift i a h (algebraMap S (AdjoinRoot g) x) = i x := AdjoinRoot.lift_of h

section Fibre

variable {F : Type} [Field F] [DecidableEq F]

/-- The level-three parameters at a field-valued point `φ` of `A`. -/
def fieldParams (φ : A →+* F) : FieldParams F :=
  FieldParams.mk (φ (w R)) (φ (cCoord R))
    (by rw [← map_pow, ← map_one φ, ← map_add, ← map_add, hw, map_zero])
    (by have := ((three_isUnit R).map φ).ne_zero; rwa [map_ofNat] at this)
    ((c_isUnit R).map φ).ne_zero
    (by
      have := ((e_isUnit R).map φ).ne_zero
      simpa only [map_add, map_mul, map_pow, map_ofNat] using! this)
    (by
      have := ((f_isUnit R).map φ).ne_zero
      simpa only [map_sub, map_mul, map_ofNat] using! this)

@[simp] theorem fieldParams_w (φ : A →+* F) : (fieldParams R φ).w = φ (w R) := rfl
@[simp] theorem fieldParams_c (φ : A →+* F) : (fieldParams R φ).c = φ (cCoord R) := rfl

theorem map_i3 (φ : A →+* F) : φ (i3 R) = (3 : F)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_ofNat φ 3, ← map_mul, three_mul_i3, map_one])

/-- **The fibre of the universal curve at `φ` is the curve of `fieldParams φ`.** -/
theorem curve_map (φ : A →+* F) : (universalCurve R).map φ = (fieldParams R φ).curve := by
  ext
  · simp [universalCurve, FieldParams.curve, FieldParams.a1, fieldParams, a1Coord_formula]
    left; exact map_ofNat φ 3
  · simp [universalCurve, FieldParams.curve]
  · simp only [universalCurve, FieldParams.curve, FieldParams.a3, fieldParams,
      WeierstrassCurve.map_a₃]
    rw [a3_form]; simp [map_i3, map_ofNat]
  · simp [universalCurve, FieldParams.curve]
  · simp [universalCurve, FieldParams.curve]

/-- The left and right inclusions into `Y(9) = LP ⊗ LQ`. -/
abbrev inclP : LP R →ₐ[A] LevelNine R := Algebra.TensorProduct.includeLeft
abbrev inclQ : LQ R →ₐ[A] LevelNine R := Algebra.TensorProduct.includeRight

/-- The cube roots for `P` at a field-valued point `ψ` of `Y(9)`. -/
def rootsP (ψ : LevelNine R →+* F) : (fieldParams R (ψ.comp ι)).PRoots where
  u := ψ (inclP R (uP R))
  v := ψ (inclP R (vP R))
  hu := by
    have h := congrArg (ψ.comp (inclP R).toRingHom) (uP_cube R)
    simp only [map_pow, ZW.eval_map] at h
    simpa [fieldParams] using! h
  hv := by
    have h := congrArg (ψ.comp (inclP R).toRingHom) (vP_cube R)
    simp only [map_pow, ZW.eval_map] at h
    simpa [fieldParams] using! h

/-- The cube roots for `Q` at a field-valued point `ψ` of `Y(9)`. -/
def rootsQ (ψ : LevelNine R →+* F) : (fieldParams R (ψ.comp ι)).QRoots where
  u := ψ (inclQ R (uQ R))
  v := ψ (inclQ R (vQ R))
  hu := by
    have h := congrArg (ψ.comp (inclQ R).toRingHom) (uQ_cube R)
    simp only [map_pow, ZW.eval_map] at h
    simpa [fieldParams] using! h
  hv := by
    have h := congrArg (ψ.comp (inclQ R).toRingHom) (vQ_cube R)
    simp only [map_pow, ZW.eval_map] at h
    simpa [fieldParams] using! h

/-- **Every field-valued point of `Y(9)` carries a full level-nine structure lifting the
level-three one**: `3P = T`, `3Q = Q₀`, and `P`, `Q` independent of order nine. -/
theorem fibre_levelNine (ψ : LevelNine R →+* F) :
    (3 : ℕ) • (rootsP R ψ).point = (fieldParams R (ψ.comp ι)).T ∧
      (3 : ℕ) • (rootsQ R ψ).point = (fieldParams R (ψ.comp ι)).Q0 ∧
      ∀ m n : ℤ, m • (rootsP R ψ).point + n • (rootsQ R ψ).point = 0 →
        (9 : ℤ) ∣ m ∧ (9 : ℤ) ∣ n :=
  ⟨(rootsP R ψ).three_nsmul, (rootsQ R ψ).three_nsmul,
    (fieldParams R (ψ.comp ι)).levelNine_indep _ _⟩

-- Mathlib v4.34: this proof needs the project-wide transparency setting.
set_option backward.isDefEq.respectTransparency false in
/-- **Every choice of cube roots over a field-valued point `φ` of `Y(3)` is realised by a
point of `Y(9)` over `φ`.** -/
theorem exists_point (φ : A →+* F) (r : (fieldParams R φ).PRoots)
    (s : (fieldParams R φ).QRoots) :
    ∃ ψ : LevelNine R →+* F, ψ.comp ι = φ ∧
      ψ (inclP R (uP R)) = r.u ∧ ψ (inclP R (vP R)) = r.v ∧
      ψ (inclQ R (uQ R)) = s.u ∧ ψ (inclQ R (vQ R)) = s.v := by
  letI : Algebra A F := φ.toAlgebra
  have hP1 : (Polynomial.X ^ 3 - Polynomial.C (kuP.eval (w R) c)).eval₂ φ r.u = 0 := by
    have := r.hu
    simp only [fieldParams, ← ZW.eval_map] at this
    simp [this]
  let fP1 : LP1 R →+* F := AdjoinRoot.lift φ r.u hP1
  have hP2 : (Polynomial.X ^ 3 - Polynomial.C (algebraMap A (LP1 R) (kvP.eval (w R) c))).eval₂
      fP1 r.v = 0 := by
    have := r.hv
    simp only [fieldParams, ← ZW.eval_map] at this
    simp [fP1, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, this]
  let fP : LP R →+* F := AdjoinRoot.lift fP1 r.v hP2
  have hQ1 : (Polynomial.X ^ 3 - Polynomial.C (kuQ.eval (w R) c)).eval₂ φ s.u = 0 := by
    have := s.hu
    simp only [fieldParams, ← ZW.eval_map] at this
    simp [this]
  let fQ1 : LQ1 R →+* F := AdjoinRoot.lift φ s.u hQ1
  have hQ2 : (Polynomial.X ^ 3 - Polynomial.C (algebraMap A (LQ1 R) (kvQ.eval (w R) c))).eval₂
      fQ1 s.v = 0 := by
    have := s.hv
    simp only [fieldParams, ← ZW.eval_map] at this
    simp [fQ1, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, this]
  let fQ : LQ R →+* F := AdjoinRoot.lift fQ1 s.v hQ2
  have cP : ∀ x : A, fP (algebraMap A (LP R) x) = algebraMap A F x := by
    intro x
    rw [IsScalarTower.algebraMap_apply A (LP1 R) (LP R), RingHom.algebraMap_toAlgebra]
    simp only [fP, fP1]
    rw [lift_algebraMap, lift_algebraMap]
  have cQ : ∀ x : A, fQ (algebraMap A (LQ R) x) = algebraMap A F x := by
    intro x
    rw [IsScalarTower.algebraMap_apply A (LQ1 R) (LQ R), RingHom.algebraMap_toAlgebra]
    simp only [fQ, fQ1]
    rw [lift_algebraMap, lift_algebraMap]
  let gP : LP R →ₐ[A] F := { fP with commutes' := cP }
  let gQ : LQ R →ₐ[A] F := { fQ with commutes' := cQ }
  refine ⟨(Algebra.TensorProduct.lift gP gQ (fun _ _ => Commute.all _ _)).toRingHom,
    ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [RingHom.algebraMap_toAlgebra]
  · show (Algebra.TensorProduct.lift gP gQ _) (uP R ⊗ₜ 1) = r.u
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    show fP (algebraMap (LP1 R) (LP R) (CubeRootExtension.root _)) = r.u
    simp only [fP, fP1]
    rw [lift_algebraMap, AdjoinRoot.lift_root]
  · show (Algebra.TensorProduct.lift gP gQ _) (vP R ⊗ₜ 1) = r.v
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    show fP (CubeRootExtension.root _) = r.v
    simp only [fP]
    rw [AdjoinRoot.lift_root]
  · show (Algebra.TensorProduct.lift gP gQ _) (1 ⊗ₜ uQ R) = s.u
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    show fQ (algebraMap (LQ1 R) (LQ R) (CubeRootExtension.root _)) = s.u
    simp only [fQ, fQ1]
    rw [lift_algebraMap, AdjoinRoot.lift_root]
  · show (Algebra.TensorProduct.lift gP gQ _) (1 ⊗ₜ vQ R) = s.v
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    show fQ (CubeRootExtension.root _) = s.v
    simp only [fQ]
    rw [AdjoinRoot.lift_root]

/-- **Geometric fibres of `Y(9) → Y(3)`.**  Over an algebraically closed point `φ` of `Y(3)`,
every level-nine structure `(P, Q)` with `3P = T`, `3Q = Q₀` on the fibre curve is the marking
of a point `ψ` of `Y(9)` over `φ` (through its cube roots), and distinct cube-root data give
distinct structures (`PRoots.point_injective`, `QRoots.point_injective`). -/
theorem every_lift_realised [IsAlgClosed F] (φ : A →+* F)
    (P Q : (fieldParams R φ).curve.toAffine.Point)
    (hP : (3 : ℕ) • P = (fieldParams R φ).T) (hQ : (3 : ℕ) • Q = (fieldParams R φ).Q0) :
    ∃ (r : (fieldParams R φ).PRoots) (s : (fieldParams R φ).QRoots) (ψ : LevelNine R →+* F),
      r.point = P ∧ s.point = Q ∧ ψ.comp ι = φ ∧
      ψ (inclP R (uP R)) = r.u ∧ ψ (inclP R (vP R)) = r.v ∧
      ψ (inclQ R (uQ R)) = s.u ∧ ψ (inclQ R (vQ R)) = s.v := by
  obtain ⟨r, hr⟩ := FieldParams.PRoots.exists_of_three_nsmul P hP
  obtain ⟨s, hs⟩ := FieldParams.QRoots.exists_of_three_nsmul Q hQ
  obtain ⟨ψ, h⟩ := exists_point R φ r s
  exact ⟨r, s, ψ, hr, hs, h⟩

end Fibre

end StandardModularLevelNine
end VasiuICM

#print axioms VasiuICM.StandardModularLevelNine.levelNine_etale
#print axioms VasiuICM.StandardModularLevelNine.levelNine_comap_surjective
#print axioms VasiuICM.StandardModularLevelNine.markingP_onCurve
#print axioms VasiuICM.StandardModularLevelNine.fibre_levelNine
#print axioms VasiuICM.StandardModularLevelNine.every_lift_realised
