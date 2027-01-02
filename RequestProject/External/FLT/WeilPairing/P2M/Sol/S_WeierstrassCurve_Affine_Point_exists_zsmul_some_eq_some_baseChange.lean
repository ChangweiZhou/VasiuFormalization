/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `P2M/Sol/S_WeierstrassCurve_Affine_Point_exists_zsmul_some_eq_some_baseChange.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0 (see `WeilPairing/Compat.lean`).
-/
import RequestProject.External.FLT.WeilPairing.EDSCompat
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Logic.Embedding.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.Torsion.Basic
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilPairing.Compat
namespace P2MW.S_WeierstrassCurve_Affine_Point_exists_zsmul_some_eq_some_baseChange

section PortCardMulXY

namespace PortCard

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial
open scoped Polynomial.Bivariate

theorem zsmul_some_eq_some_jac {F : Type*} [Field F] [DecidableEq F] (V : WeierstrassCurve F)
    {x y : F} (h : V.toAffine.Nonsingular x y) {n : ℤ} (hψ : (V.ψ n).evalEval x y ≠ 0) :
    ∃ h' : V.toAffine.Nonsingular ((V.φ n).evalEval x y / (V.ψ n).evalEval x y ^ 2)
        ((V.ωeFLT n).evalEval x y / (V.ψ n).evalEval x y ^ 3),
      n • Point.some (x := x) (y := y) h = Point.some (x := (V.φ n).evalEval x y / (V.ψ n).evalEval x y ^ 2)
        (y := (V.ωeFLT n).evalEval x y / (V.ψ n).evalEval x y ^ 3) h' := by
  have key := zsmul_eq_smulEval_FLT V h n
  have hVz : smulEvalFLT V x y n 2 ≠ 0 := hψ
  have hV := key ▸ (n • Jacobian.Point.fromAffine (Point.some (x := x) (y := y) h)).nonsingular
  have hQeq : (n • Jacobian.Point.fromAffine (Point.some (x := x) (y := y) h)) =
      Jacobian.Point.mk hV := Jacobian.Point.ext key
  refine ⟨(Jacobian.nonsingular_of_Z_ne_zero hVz).mp hV, ?_⟩
  calc n • Point.some (x := x) (y := y) h
      = Jacobian.Point.toAffineAddEquiv V
          (n • Jacobian.Point.fromAffine (Point.some (x := x) (y := y) h)) := by
        rw [map_zsmul, ← Jacobian.Point.toAffineAddEquiv_symm_apply,
          AddEquiv.apply_symm_apply]
    _ = _ := by
        rw [hQeq, Jacobian.Point.toAffineAddEquiv_apply]
        exact Jacobian.Point.toAffineLift_of_Z_ne_zero hVz

theorem some_congr {F : Type*} [CommRing F] {V : Affine F} {x₁ x₂ y₁ y₂ : F} (ex : x₁ = x₂)
    (ey : y₁ = y₂) (h₁ : V.Nonsingular x₁ y₁) :
    ∃ h₂ : V.Nonsingular x₂ y₂, Point.some (x := x₁) (y := y₁) h₁ = Point.some (x := x₂) (y := y₂) h₂ := by
  subst ex ey; exact ⟨h₁, rfl⟩

universe u v in

theorem exists_zsmul_some_eq_some_baseChange {R : Type u} [CommRing R] (W : WeierstrassCurve R)
    (n : ℤ) : ∃ ω : R[X][Y], ∀ {F : Type v} [Field F] [DecidableEq F] [Algebra R F] {x y : F}
      (h : (W.baseChange F).toAffine.Nonsingular x y),
      ((W.baseChange F).ψ n).evalEval x y ≠ 0 →
        ∃ h' : (W.baseChange F).toAffine.Nonsingular
            (((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x)
            ((ω.map (mapRingHom (algebraMap R F))).evalEval x y /
              ((W.baseChange F).ψ n).evalEval x y ^ 3),
          n • Point.some (x := x) (y := y) h =
            Point.some (x := ((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x)
              (y := (ω.map (mapRingHom (algebraMap R F))).evalEval x y /
                ((W.baseChange F).ψ n).evalEval x y ^ 3) h' := by
  refine ⟨W.ωeFLT n, ?_⟩
  intro F _ _ _ x y h hψ
  have hω : (W.baseChange F).ωeFLT n = (W.ωeFLT n).map (mapRingHom (algebraMap R F)) := by
    rw [WeierstrassCurve.baseChange, map_ωe_FLT]
  obtain ⟨h₁, e₁⟩ := zsmul_some_eq_some_jac (W.baseChange F) h hψ
  have ex : ((W.baseChange F).φ n).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 2 =
      ((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x := by
    rw [(W.baseChange F).evalEval_φ_FLT h.left n, (W.baseChange F).evalEval_ψ_sq_FLT h.left n]
  have ey : ((W.baseChange F).ωeFLT n).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 3 =
      ((W.ωeFLT n).map (mapRingHom (algebraMap R F))).evalEval x y /
        ((W.baseChange F).ψ n).evalEval x y ^ 3 := by
    rw [hω]
  obtain ⟨h₂, e₂⟩ := some_congr ex ey h₁
  exact ⟨h₂, e₁.trans e₂⟩

end PortCard

end PortCardMulXY

universe u v

theorem solution {R : Type u} [CommRing R] (W : WeierstrassCurve R) (n : ℤ) : ∃ ω : Polynomial (Polynomial R), ∀ {F : Type v} [Field F] [DecidableEq F] [Algebra R F] {x y : F} (h : (W.baseChange F).toAffine.Nonsingular x y), ((W.baseChange F).ψ n).evalEval x y ≠ 0 → ∃ h' : (W.baseChange F).toAffine.Nonsingular (((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x) ((ω.map (Polynomial.mapRingHom (algebraMap R F))).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 3), n • WeierstrassCurve.Affine.Point.some (x := x) (y := y) h = WeierstrassCurve.Affine.Point.some (x := (((W.baseChange F).Φ n).eval x / ((W.baseChange F).ΨSq n).eval x)) (y := ((ω.map (Polynomial.mapRingHom (algebraMap R F))).evalEval x y / ((W.baseChange F).ψ n).evalEval x y ^ 3)) h' :=
  PortCard.exists_zsmul_some_eq_some_baseChange W n
