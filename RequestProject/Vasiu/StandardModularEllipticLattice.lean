import RequestProject.Vasiu.StandardModularHodgePeriod
import RequestProject.Vasiu.StandardModularRationalHodgeStabilizer
import RequestProject.Vasiu.ModularCurveSpecialPoints
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

namespace VasiuICM
namespace StandardModularEllipticLattice

open ModularCurveShimura
open StandardModularHodgePeriod
open StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer

noncomputable def periodPair (J : HodgeDomain) : PeriodPair where
  ω₁ := 1
  ω₂ := period J
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have him := congrArg Complex.im h
    have ht : t = 0 := by
      have hprod : t * (period J).im = 0 := by
        simpa using! him
      exact (mul_eq_zero.mp hprod).resolve_right (period_im_ne_zero J)
    have hre := congrArg Complex.re h
    refine ⟨?_, ht⟩
    simpa [ht] using! hre

theorem periodPair_ω₁ (J : HodgeDomain) :
    (periodPair J).ω₁ = 1 := rfl

theorem periodPair_ω₂ (J : HodgeDomain) :
    (periodPair J).ω₂ = period J := rfl

noncomputable def periodLattice (J : HodgeDomain) : Submodule ℤ ℂ :=
  (periodPair J).lattice

theorem periodLattice_mem_iff (J : HodgeDomain) (z : ℂ) :
    z ∈ periodLattice J ↔
      ∃ m n : ℤ, m * (1 : ℂ) + n * period J = z := by
  simpa [periodLattice, periodPair] using!
    (PeriodPair.mem_lattice (L := periodPair J) (x := z))

abbrev IntegralRealMatrixGL2 := Matrix.GeneralLinearGroup (Fin 2) ℝ

noncomputable def integralMatrixToReals (z : IntegralMatrixGL2) :
    IntegralRealMatrixGL2 :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) z

theorem rationalToRealGL2_integralMatrixPoint (z : IntegralMatrixGL2) :
    rationalToRealGL2 (integralMatrixPoint z) = integralMatrixToReals z := by
  rw [rationalToRealGL2_eq_map]
  simp [integralMatrixPoint, integralMatrixToRationals, integralMatrixToReals]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem integralMatrixPoint_inv (z : IntegralMatrixGL2) :
    integralMatrixPoint (z⁻¹) = (integralMatrixPoint z)⁻¹ := by
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simp [integralMatrixPoint, integralMatrixToRationals]

private theorem group_conjugation_inv (Q J : RealGL2) :
    Q⁻¹ * (Q * J * Q⁻¹) * Q = J := by
  group

private theorem complex_denominator_cancel
    (a b c d e f : ℤ) (τ : ℂ)
    (hden : (d : ℂ) - (c : ℂ) * τ ≠ 0)
    (h11 : (e : ℂ) * (b : ℂ) + (f : ℂ) * (d : ℂ) = 1)
    (h10 : (e : ℂ) * (a : ℂ) + (f : ℂ) * (c : ℂ) = 0) :
    ((f : ℂ) - (e : ℂ) * (((a : ℂ) * τ - (b : ℂ)) /
        ((d : ℂ) - (c : ℂ) * τ))) *
      ((d : ℂ) - (c : ℂ) * τ) = 1 := by
  have hden' : (d : ℂ) - τ * (c : ℂ) ≠ 0 := by
    simpa [mul_comm] using! hden
  field_simp [hden, hden']
  linear_combination h11 - τ * h10

theorem scaled_periodLattice_mem
    (z : IntegralMatrixGL2) (J : HodgeDomain)
    {w : ℂ}
    (hw : w ∈ periodLattice
      (rationalConjugateHodgePoint (integralMatrixPoint z) J)) :
    ((z 1 1 : ℤ) : ℂ) * w - ((z 1 0 : ℤ) : ℂ) * period J * w ∈
      periodLattice J := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  let a : ℤ := z 0 0
  let b : ℤ := z 0 1
  let c : ℤ := z 1 0
  let d : ℤ := z 1 1
  obtain ⟨m, n, hw'⟩ := (periodLattice_mem_iff K w).mp hw
  have hperiod := period_rational_conjugation
    (integralMatrixPoint z) J
  have hmatrix := rationalToRealGL2_integralMatrixPoint z
  have hperiod' : period K =
      (((a : ℝ) : ℂ) * period J - (b : ℂ)) /
        (((d : ℝ) : ℂ) - (c : ℂ) * period J) := by
    simpa [K, a, b, c, d, hmatrix, integralMatrixToReals] using! hperiod
  apply (periodLattice_mem_iff J _).2
  refine ⟨m * d - n * b, n * a - m * c, ?_⟩
  change ((m * d - n * b : ℤ) : ℂ) * (1 : ℂ) +
      ((n * a - m * c : ℤ) : ℂ) * period J =
      (d : ℂ) * w - (c : ℂ) * period J * w
  rw [← hw', hperiod']
  have hden : ((d : ℝ) : ℂ) - (c : ℂ) * period J ≠ 0 := by
    intro h
    have hz : period K = 0 := by rw [hperiod', h]; simp
    exact period_im_ne_zero K (by simp [hz])
  have hden' : ((d : ℝ) : ℂ) - period J * (c : ℂ) ≠ 0 := by
    simpa [mul_comm] using! hden
  have hfactor (x : ℂ) :
      (d : ℂ) * x - (c : ℂ) * period J * x =
        ((d : ℂ) - (c : ℂ) * period J) * x := by
    ring
  rw [hfactor]
  field_simp [hden, hden']
  push_cast
  ring

/-! The preceding inclusion is an equality after the exact integral change of
period coordinates.  The converse uses the actual inverse matrix in
`GL₂(ℤ)`, so this is not a rational-level or caller-selected lattice
identification. -/
theorem scaled_periodLattice_mem_iff
    (z : IntegralMatrixGL2) (J : HodgeDomain) {w : ℂ} :
    w ∈ periodLattice
        (rationalConjugateHodgePoint (integralMatrixPoint z) J) ↔
      (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w ∈
        periodLattice J := by
  constructor
  · intro hw
    have h := scaled_periodLattice_mem z J hw
    convert h using 1; ring
  · intro hw
    let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
    have hKinv : rationalConjugateHodgePoint (integralMatrixPoint (z⁻¹)) K = J := by
      apply Subtype.ext
      have hz := integralMatrixPoint_inv z
      rw [hz]
      change (rationalToRealGL2 (integralMatrixPoint z)⁻¹ *
          (rationalToRealGL2 (integralMatrixPoint z) * J.1 *
            (rationalToRealGL2 (integralMatrixPoint z))⁻¹) *
          (rationalToRealGL2 (integralMatrixPoint z)⁻¹)⁻¹) = J.1
      rw [map_inv rationalToRealGL2, inv_inv]
      exact group_conjugation_inv (rationalToRealGL2 (integralMatrixPoint z)) J.1
    have hw' : (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w ∈
        periodLattice (rationalConjugateHodgePoint (integralMatrixPoint (z⁻¹)) K) := by
      rw [hKinv]
      exact hw
    have hscaled := scaled_periodLattice_mem (z⁻¹) K
      (w := (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w) hw'
    let a : ℤ := z 0 0
    let b : ℤ := z 0 1
    let c : ℤ := z 1 0
    let d : ℤ := z 1 1
    let e : ℤ := z⁻¹ 1 0
    let f : ℤ := z⁻¹ 1 1
    have hperiod := period_rational_conjugation
      (integralMatrixPoint z) J
    have hmatrix := rationalToRealGL2_integralMatrixPoint z
    have hperiod' : period K =
        (((a : ℝ) : ℂ) * period J - (b : ℂ)) /
          (((d : ℝ) : ℂ) - (c : ℂ) * period J) := by
      simpa [K, a, b, c, d, hmatrix, integralMatrixToReals] using! hperiod
    have hden : ((d : ℝ) : ℂ) - (c : ℂ) * period J ≠ 0 := by
      intro h
      have hz : period K = 0 := by rw [hperiod', h]; simp
      exact period_im_ne_zero K (by simp [hz])
    have h11 : e * b + f * d = 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) z.inv_val
      simpa [Matrix.mul_apply, Fin.sum_univ_two, e, f, a, b, c, d] using! h
    have h10 : e * a + f * c = 0 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) z.inv_val
      simpa [Matrix.mul_apply, Fin.sum_univ_two, e, f, a, b, c, d] using! h
    have h11C : (e : ℂ) * (b : ℂ) + (f : ℂ) * (d : ℂ) = 1 := by
      exact_mod_cast h11
    have h10C : (e : ℂ) * (a : ℂ) + (f : ℂ) * (c : ℂ) = 0 := by
      exact_mod_cast h10
    have hprod :
        ((((z⁻¹ : IntegralMatrixGL2) 1 1 : ℤ) : ℂ) -
            (((z⁻¹ : IntegralMatrixGL2) 1 0 : ℤ) : ℂ) * period K) *
          (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) = 1 := by
      rw [hperiod']
      simpa [a, b, c, d, e, f] using!
        complex_denominator_cancel a b c d e f (period J) hden h11C h10C
    have hwK :
        ((((z⁻¹ : IntegralMatrixGL2) 1 1 : ℤ) : ℂ) -
            (((z⁻¹ : IntegralMatrixGL2) 1 0 : ℤ) : ℂ) * period K) *
          ((((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w) ∈
        periodLattice K := by
      convert hscaled using 1; ring
    rw [show w =
      ((((z⁻¹ : IntegralMatrixGL2) 1 1 : ℤ) : ℂ) -
          (((z⁻¹ : IntegralMatrixGL2) 1 0 : ℤ) : ℂ) * period K) *
        ((((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w) by
      rw [← mul_assoc, hprod, one_mul]]
    exact hwK

theorem scaled_periodLattice_preimage_eq
    (z : IntegralMatrixGL2) (J : HodgeDomain) :
    {w : ℂ |
        (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * period J) * w ∈
          periodLattice J} =
      (periodLattice
        (rationalConjugateHodgePoint (integralMatrixPoint z) J) : Set ℂ) := by
  ext w
  exact (scaled_periodLattice_mem_iff z J).symm

end StandardModularEllipticLattice
end VasiuICM
