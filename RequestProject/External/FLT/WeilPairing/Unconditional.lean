/-
Repository adapter (not a donor file) for the Weil-pairing closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0).

The donor endpoints `weilPairing0_linComb_linComb_eq_zpow_det`, `weilPairing0_galois` and
`eq_zero_of_forall_weilPairing0_eq_one` carry the hypothesis
`[IsDedekindDomain (W⁄K).CoordinateRing]`.  Over an algebraically closed field this hypothesis is
discharged by the (also ported) `WeierstrassCurve.Affine.CoordinateRing.isDedekindDomain`; this
file records the resulting unconditional statements and the `SL₂` invariance corollary.
-/
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_CoordinateRing_isDedekindDomain
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_weilPairing0_linComb_linComb_eq_zpow_det
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_weilPairing0_galois
import RequestProject.External.FLT.WeilPairing.Theorems.Thm_WeierstrassCurve_Affine_eq_zero_of_forall_weilPairing0_eq_one

set_option autoImplicit false

namespace WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- The affine coordinate ring of an elliptic curve base changed to an algebraically closed
field is a Dedekind domain. -/
theorem isDedekindDomain_coordinateRing_baseChange : IsDedekindDomain (W⁄K).CoordinateRing :=
  WeierstrassCurve.Affine.CoordinateRing.isDedekindDomain (W.baseChange K)

/-- **Determinant law** for the Weil pairing, unconditionally:
`e(aS + cT, bS + dT) = e(S, T) ^ det g` for `g = !![a, b; c, d]` and `n`-torsion `S`, `T`. -/
theorem weilPairing0_linComb_linComb_eq_zpow_det' {n : ℕ} (hn : (n : K) ≠ 0)
    (S T : (W⁄K).Point) (hS : (n : ℤ) • S = 0) (hT : (n : ℤ) • T = 0)
    (g : Matrix (Fin 2) (Fin 2) ℤ) :
    weilPairing0 W K n (g 0 0 • S + g 1 0 • T) (g 0 1 • S + g 1 1 • T) =
      weilPairing0 W K n S T ^ g.det :=
  haveI := isDedekindDomain_coordinateRing_baseChange (K := K) W
  weilPairing0_linComb_linComb_eq_zpow_det W hn S T hS hT g

/-- `SL₂(ℤ)`-invariance of the Weil pairing. -/
theorem weilPairing0_linComb_linComb_eq_of_det_eq_one {n : ℕ} (hn : (n : K) ≠ 0)
    (S T : (W⁄K).Point) (hS : (n : ℤ) • S = 0) (hT : (n : ℤ) • T = 0)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (hg : g.det = 1) :
    weilPairing0 W K n (g 0 0 • S + g 1 0 • T) (g 0 1 • S + g 1 1 • T) =
      weilPairing0 W K n S T := by
  rw [weilPairing0_linComb_linComb_eq_zpow_det' W hn S T hS hT g, hg, zpow_one]

/-- **Galois equivariance** of the Weil pairing, unconditionally. -/
theorem weilPairing0_galois' {n : ℕ} (hn : (n : K) ≠ 0) (σ : K ≃ₐ[F] K) (S T : (W⁄K).Point)
    (hS : (n : ℤ) • S = 0) (hT : (n : ℤ) • T = 0) :
    ((weilPairing0 W K n (σ • S) (σ • T) : Kˣ) : K) = σ (weilPairing0 W K n S T) :=
  haveI := isDedekindDomain_coordinateRing_baseChange (K := K) W
  weilPairing0_galois W hn σ S T hS hT

/-- **Nondegeneracy** of the Weil pairing, unconditionally. -/
theorem eq_zero_of_forall_weilPairing0_eq_one' {n : ℕ} (hn : (n : K) ≠ 0) (T : (W⁄K).Point)
    (hT : (n : ℤ) • T = 0) (h : ∀ S : (W⁄K).Point, (n : ℤ) • S = 0 → weilPairing0 W K n S T = 1) :
    T = 0 :=
  haveI := isDedekindDomain_coordinateRing_baseChange (K := K) W
  eq_zero_of_forall_weilPairing0_eq_one W hn T hT h

end WeierstrassCurve.Affine
