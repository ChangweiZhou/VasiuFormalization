import RequestProject.Vasiu.StandardModularLatticeHomothetyRigidity
import RequestProject.Vasiu.StandardModularPeriodClassifierEquivariance

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open StandardModularLatticeHomothetyRigidity StandardModularPeriodJInvariant
open StandardModularLatticeJRigidity StandardModularEllipticLatticeModuli
open PeriodLatticeRigidity WeierstrassCurve StandardModularFineLevelThreeScheme
noncomputable section

private lemma int_pair_ext {τ : ℂ} (hτ : τ.im ≠ 0) {a b a' b' : ℤ}
    (h : (a : ℂ) + (b : ℂ) * τ = (a' : ℂ) + (b' : ℂ) * τ) : a = a' ∧ b = b' := by
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, add_zero, zero_add] at him
  have hb : ((b : ℝ) - (b' : ℝ)) * τ.im = 0 := by linarith [him]
  have hb' : (b : ℝ) = (b' : ℝ) := by
    rcases mul_eq_zero.mp hb with h' | h'
    · linarith
    · exact absurd h' hτ
  have hbz : b = b' := by exact_mod_cast hb'
  subst hbz
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    zero_mul, sub_zero] at hre
  have : (a : ℝ) = (a' : ℝ) := by linarith
  exact ⟨by exact_mod_cast this, rfl⟩


theorem integral_matrix_of_scaled_lattice {J J' : HodgeDomain} (s : ℂ) (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ (periodPair J').lattice ↔ s*w ∈ (periodPair J).lattice) :
    ∃ z : IntegralMatrixGL2,
      J' = rationalConjugateHodgePoint (integralMatrixPoint z) J ∧
      (z 1 1 : ℂ) - (z 1 0 : ℂ) * period J = s := by
  have hτim : (period J).im ≠ 0 := period_im_ne_zero J
  -- the four integral expansions
  have h1 : s ∈ (periodPair J).lattice := by
    have h1' := (hmem 1).mp (periodPair J').ω₁_mem_lattice
    simpa using! h1'
  have h2 : s * period J' ∈ (periodPair J).lattice :=
    (hmem (period J')).mp (periodPair J').ω₂_mem_lattice
  have h3 : s⁻¹ ∈ (periodPair J').lattice := by
    refine (hmem s⁻¹).mpr ?_
    rw [mul_inv_cancel₀ hs]
    exact (periodPair J).ω₁_mem_lattice
  have h4 : s⁻¹ * period J ∈ (periodPair J').lattice := by
    refine (hmem (s⁻¹ * period J)).mpr ?_
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact (periodPair J).ω₂_mem_lattice
  obtain ⟨k₁, k₂, hk⟩ := PeriodPair.mem_lattice.mp h1
  obtain ⟨k₃, k₄, hk'⟩ := PeriodPair.mem_lattice.mp h2
  obtain ⟨l₁, l₂, hl⟩ := PeriodPair.mem_lattice.mp h3
  obtain ⟨l₃, l₄, hl'⟩ := PeriodPair.mem_lattice.mp h4
  rw [periodPair_ω₁, periodPair_ω₂] at hk hk'
  rw [periodPair_ω₁, periodPair_ω₂] at hl hl'
  -- the two composite relations
  have hcomp1 : (l₁ : ℂ) * s + (l₂ : ℂ) * (s * period J') = 1 := by
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
    rw [← hl] at hinv
    linear_combination hinv
  have hcomp2 : (l₃ : ℂ) * s + (l₄ : ℂ) * (s * period J') = period J := by
    have hinv : s * (s⁻¹ * period J) = period J := by
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    rw [← hl'] at hinv
    linear_combination hinv
  have key1 : ((l₁ * k₁ + l₂ * k₃ : ℤ) : ℂ) + ((l₁ * k₂ + l₂ * k₄ : ℤ) : ℂ) * period J
      = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * period J := by
    push_cast
    linear_combination hcomp1 + (l₁ : ℂ) * hk + (l₂ : ℂ) * hk'
  have key2 : ((l₃ * k₁ + l₄ * k₃ : ℤ) : ℂ) + ((l₃ * k₂ + l₄ * k₄ : ℤ) : ℂ) * period J
      = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * period J := by
    push_cast
    linear_combination hcomp2 + (l₃ : ℂ) * hk + (l₄ : ℂ) * hk'
  obtain ⟨e1, e2⟩ := int_pair_ext hτim key1
  obtain ⟨e3, e4⟩ := int_pair_ext hτim key2
  -- the determinant is a unit
  have hdet : (l₁ * l₄ - l₂ * l₃) * (k₁ * k₄ - k₂ * k₃) = 1 := by
    linear_combination (l₃ * k₂ + l₄ * k₄) * e1 + e4 - (l₃ * k₁ + l₄ * k₃) * e2
  have hDsq : (k₁ * k₄ - k₂ * k₃) * (k₁ * k₄ - k₂ * k₃) = 1 := by
    have hmul : (k₁ * k₄ - k₂ * k₃) * (l₁ * l₄ - l₂ * l₃) = 1 := by
      linear_combination hdet
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨hD, -⟩ | ⟨hD, -⟩ <;>
      rw [hD] <;> ring
  -- the integral matrix and its inverse
  have hAB : (!![k₄, -k₃; -k₂, k₁] : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(k₁ * k₄ - k₂ * k₃) * k₁, (k₁ * k₄ - k₂ * k₃) * k₃;
         (k₁ * k₄ - k₂ * k₃) * k₂, (k₁ * k₄ - k₂ * k₃) * k₄] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first
        | linear_combination hDsq
        | linear_combination -hDsq
        | linear_combination (0 : ℤ) * hDsq)
  have hBA : (!![(k₁ * k₄ - k₂ * k₃) * k₁, (k₁ * k₄ - k₂ * k₃) * k₃;
         (k₁ * k₄ - k₂ * k₃) * k₂, (k₁ * k₄ - k₂ * k₃) * k₄] : Matrix (Fin 2) (Fin 2) ℤ) *
      !![k₄, -k₃; -k₂, k₁] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first
        | linear_combination hDsq
        | linear_combination -hDsq
        | linear_combination (0 : ℤ) * hDsq)
  let z : IntegralMatrixGL2 :=
    { val := !![k₄, -k₃; -k₂, k₁]
      inv := !![(k₁ * k₄ - k₂ * k₃) * k₁, (k₁ * k₄ - k₂ * k₃) * k₃;
                (k₁ * k₄ - k₂ * k₃) * k₂, (k₁ * k₄ - k₂ * k₃) * k₄]
      val_inv := hAB
      inv_val := hBA }
  -- the period of the conjugate point
  have hperiod : period (rationalConjugateHodgePoint (integralMatrixPoint z) J)
      = period J' := by
    have hp := period_rational_conjugation (integralMatrixPoint z) J
    have hp' : period (rationalConjugateHodgePoint (integralMatrixPoint z) J) =
        (((k₄ : ℤ) : ℂ) * period J - ((-k₃ : ℤ) : ℂ)) /
          (((k₁ : ℤ) : ℂ) - ((-k₂ : ℤ) : ℂ) * period J) := by
      simpa [z, rationalToRealGL2_integralMatrixPoint, integralMatrixToReals] using! hp
    have hden : ((k₁ : ℤ) : ℂ) - ((-k₂ : ℤ) : ℂ) * period J ≠ 0 := by
      intro hcon
      refine hs ?_
      rw [← hk]
      push_cast at hcon ⊢
      linear_combination hcon
    rw [hp', div_eq_iff hden]
    push_cast
    linear_combination hk' - period J' * hk
  have hJ' : J' = rationalConjugateHodgePoint (integralMatrixPoint z) J :=
    (hodgeDomain_eq_of_period_eq hperiod).symm
  refine ⟨z, hJ', ?_⟩
  change (k₁ : ℂ) - ((-k₂ : ℤ) : ℂ) * period J = s
  push_cast
  linear_combination hk

end
end VasiuICM.StandardModularPeriodUniformization



namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularPeriodJInvariant StandardModularLatticeJRigidity
open StandardModularEllipticLatticeModuli PeriodLatticeRigidity WeierstrassCurve
open StandardModularPeriodWeierstrass StandardModularEllipticLattice
open ModularCurveShimura StandardModularFineLevelThreeScheme
noncomputable section

theorem lattice_scaling_of_variableChange {L K : PeriodPair} (C : VariableChange ℂ)
    (hC : C • periodModel L = periodModel K) :
    ∀ w : ℂ, w ∈ K.lattice ↔ ((C.u⁻¹ : ℂˣ) : ℂ) * w ∈ L.lattice := by
  let u : ℂ := ((C.u⁻¹ : ℂˣ) : ℂ)
  have hu : u ≠ 0 := Units.ne_zero _
  obtain ⟨h4,h6⟩ := variableChange_short C (-L.g₂/4) (-L.g₃/4) (-K.g₂/4) (-K.g₃/4) hC
  have h2 : K.g₂ = u^4 * L.g₂ := by linear_combination -4 * h4
  have h3 : K.g₃ = u^6 * L.g₃ := by linear_combination -4 * h6
  have hg2 : L.g₂ = (scalePair u hu K).g₂ := by
    rw [g₂_scalePair, h2, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu), one_mul]
  have hg3 : L.g₃ = (scalePair u hu K).g₃ := by
    rw [g₃_scalePair, h3, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hu), one_mul]
  have he := lattice_eq_of_invariants_eq L (scalePair u hu K) hg2 hg3
  intro w
  rw [he]
  exact mem_scalePair_iff u hu K w

theorem variableChange_between_periodModels_pure {L K : PeriodPair}
    (C : VariableChange ℂ) (h : C • periodModel L = periodModel K) :
    C = ⟨C.u,0,0,0⟩ := by
  have hu : ((C.u⁻¹ : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, periodModel] at h1 h2 h3
  have hs : C.s = 0 := by
    have hh := (mul_eq_zero.mp h1).resolve_left hu
    linear_combination hh / 2
  have hr : C.r = 0 := by
    have hh := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hu)
    rw [hs] at hh
    linear_combination hh / 3
  have ht : C.t = 0 := by
    have hh := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hu)
    rw [hr] at hh
    linear_combination hh / 2
  cases C
  simp_all

end
end VasiuICM.StandardModularPeriodUniformization
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass
open StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open StandardModularFineLevelThreeScheme WeierstrassCurve
noncomputable section

theorem integralMatrix_of_periodVariableChange {J K : HodgeDomain}
    (C : VariableChange ℂ) (hC : C • model K = model J) :
    ∃ z : IntegralMatrixGL2,
      K = rationalConjugateHodgePoint (integralMatrixPoint z) J ∧
      ∀ (m n : ℤ) (x y : ℂ) (hP : (model K).toAffine.Nonsingular x y),
        Affine.Point.some _ _ hP = thirdPeriodPoint K m n →
        ∃ hQ : (model J).toAffine.Nonsingular (variableChangeX C x) (variableChangeY C x y),
          Affine.Point.some _ _ hQ =
            thirdPeriodPoint J (z 1 1*m-z 0 1*n) (z 0 0*n-z 1 0*m) := by
  have hs : (C.u : ℂ) ≠ 0 := Units.ne_zero _
  have hm := lattice_scaling_of_variableChange (L := periodPair K) (K := periodPair J) C hC
  have hmem : ∀ w : ℂ, w ∈ (periodPair K).lattice ↔ (C.u : ℂ)*w ∈ (periodPair J).lattice := by
    intro w
    simpa only [Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
      using (hm ((C.u : ℂ)*w)).symm
  obtain ⟨z,hK,hden⟩ := integral_matrix_of_scaled_lattice (C.u : ℂ) hs hmem
  refine ⟨z,hK,?_⟩
  intro m n x y hP hp
  have hCp : C = ⟨Units.mk0 (C.u : ℂ) hs,0,0,0⟩ := by
    simpa using! variableChange_between_periodModels_pure
      (L := periodPair K) (K := periodPair J) C hC
  obtain ⟨hQ,hq⟩ := affine_toPoint_of_homothety hs hmem
    (periodPair_discriminantNeZero K) (periodPair_discriminantNeZero J) hP hp
  have hcX : variableChangeX C x = variableChangeX ⟨Units.mk0 (C.u : ℂ) hs,0,0,0⟩ x :=
    congrArg (fun V => variableChangeX V x) hCp
  have hcY : variableChangeY C x y = variableChangeY ⟨Units.mk0 (C.u : ℂ) hs,0,0,0⟩ x y :=
    congrArg (fun V => variableChangeY V x y) hCp
  rw [hcX,hcY]
  refine ⟨hQ,hq.trans ?_⟩
  change uniformizationAddHom J ((C.u : ℂ) * (((m : ℂ) + n * period K) / 3)) = _
  rw [hK, ← hden]
  exact integral_thirdPeriodPoint z J m n

end
end VasiuICM.StandardModularPeriodUniformization

