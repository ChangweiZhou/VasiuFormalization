import RequestProject.Vasiu.PositiveDiagonalPeriodTraceIdentity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiation of the actual finite trace and its normalized target
Weierstrass coordinates. These are analytic functions, not yet elements of
the source algebraic function field or a supplied scheme isogeny. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)

def positiveDiagonalPeriodDerivativeTrace (z : ℂ) : ℂ :=
  ∑ k : Fin d, (periodPair J).derivWeierstrassP (z+(k.val:ℂ)/(d:ℂ))

theorem positiveDiagonalPeriodDerivativeTrace_identity
    (z : ℂ) (hz : (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    positiveDiagonalPeriodDerivativeTrace J d z = (d:ℂ)^3 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).derivWeierstrassP ((d:ℂ)*z) := by
  have hs : HasDerivAt
      (fun w : ℂ => ∑ k : Fin d, (periodPair J).weierstrassP (w+(k.val:ℂ)/(d:ℂ)))
      (positiveDiagonalPeriodDerivativeTrace J d z) z := by
    -- Mathlib Dec 2026: `apply HasDerivAt.fun_sum` times out on unification; name the summands.
    refine HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (k : Fin d) (w : ℂ) => (periodPair J).weierstrassP (w+(k.val:ℂ)/(d:ℂ)))
      (A' := fun (k : Fin d) => (periodPair J).derivWeierstrassP (z+(k.val:ℂ)/(d:ℂ)))
      (fun k hk => ?_)
    have h := ((periodPair J).analyticOnNhd_weierstrassP _
      (positiveDiagonalPeriod_shift_not_mem J d hd z hz k)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (periodPair J).weierstrassP (w+(k.val:ℂ)/(d:ℂ)))
        (deriv (periodPair J).weierstrassP (z+(k.val:ℂ)/(d:ℂ)) * 1) z :=
      HasDerivAt.comp (h := fun w : ℂ => w+(k.val:ℂ)/(d:ℂ)) z h
        ((hasDerivAt_id' z).add_const ((k.val:ℂ)/(d:ℂ)))
    simpa only [PeriodPair.deriv_weierstrassP, mul_one] using! h2
  have hl : HasDerivAt (positiveDiagonalPeriodTrace J d)
      (positiveDiagonalPeriodDerivativeTrace J d z) z := by
    change HasDerivAt (fun w => positiveDiagonalPeriodTrace J d w) _ z
    simp_rw [positiveDiagonalPeriodTrace_eq_sum J d hd]
    exact hs.sub_const (∑ k : Fin d, (periodPair J).weierstrassP ((k.val:ℂ)/(d:ℂ)))
  have ht := ((periodPair (positiveDiagonalPeriodHodge J d hd)).analyticOnNhd_weierstrassP
    _ hz).differentiableAt.hasDerivAt
  have hr : HasDerivAt (fun w : ℂ => (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*w))
      ((d:ℂ)^3 * (periodPair (positiveDiagonalPeriodHodge J d hd)).derivWeierstrassP ((d:ℂ)*z)) z := by
    convert (ht.comp z ((hasDerivAt_id z).const_mul (d:ℂ))).const_mul ((d:ℂ)^2) using 1 <;>
      -- Mathlib v4.31: `convert` also leaves instance goals, closed by `rfl`.
      (try simp only [PeriodPair.deriv_weierstrassP, mul_one]) <;> first | rfl | ring
  have hf : positiveDiagonalPeriodTrace J d = fun w : ℂ => (d:ℂ)^2 *
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*w) :=
    funext (positiveDiagonalPeriodTrace_identity J d hd)
  rw [hf] at hl
  exact hl.unique hr

def positiveDiagonalPeriodTraceX (z : ℂ) : ℂ :=
  positiveDiagonalPeriodTrace J d z / (d:ℂ)^2

def positiveDiagonalPeriodTraceY (z : ℂ) : ℂ :=
  positiveDiagonalPeriodDerivativeTrace J d z / (2*(d:ℂ)^3)

@[simp] theorem positiveDiagonalPeriodTraceX_eq (z : ℂ) :
    positiveDiagonalPeriodTraceX J d z =
      (periodPair (positiveDiagonalPeriodHodge J d hd)).weierstrassP ((d:ℂ)*z) := by
  rw [positiveDiagonalPeriodTraceX, positiveDiagonalPeriodTrace_identity J d hd]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)]

theorem positiveDiagonalPeriodTraceY_eq (z : ℂ)
    (hz : (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    positiveDiagonalPeriodTraceY J d z =
      (periodPair (positiveDiagonalPeriodHodge J d hd)).derivWeierstrassP ((d:ℂ)*z)/2 := by
  rw [positiveDiagonalPeriodTraceY,positiveDiagonalPeriodDerivativeTrace_identity J d hd z hz]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)]

/-- Exact target equation for the finite rational-expression candidates,
proved analytically; realizing them in the actual function field is separate. -/
theorem positiveDiagonalPeriodTrace_on_target (z : ℂ)
    (hz : (d:ℂ)*z ∉ periodLattice (positiveDiagonalPeriodHodge J d hd)) :
    (positiveDiagonalPeriodTraceY J d z)^2 =
      (positiveDiagonalPeriodTraceX J d z)^3 +
      (model (positiveDiagonalPeriodHodge J d hd)).a₄ * positiveDiagonalPeriodTraceX J d z +
      (model (positiveDiagonalPeriodHodge J d hd)).a₆ := by
  rw [positiveDiagonalPeriodTraceX_eq J d hd,positiveDiagonalPeriodTraceY_eq J d hd z hz]
  exact point_on_model (positiveDiagonalPeriodHodge J d hd) ((d:ℂ)*z) hz

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodDerivativeTrace_identity
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalPeriodTrace_on_target
