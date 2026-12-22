import RequestProject.Vasiu.StandardModularLatticeJRigidity
import RequestProject.Vasiu.StandardModularPeriodCoordinate

/-!
# Injectivity of the modular complex uniformization map

This module proves the converse of the invariance theorems on the modular side: if the
period lattices of two represented Hodge points are homothetic, then the points are
already related by the exact represented `GL₂(ℤ)` action.  Combined with the lattice
rigidity of `StandardModularLatticeJRigidity`, this makes the whole chain

`ComplexShimuraPoints gl2ZHatLevel → PeriodLatticeModuli → ComplexEllipticModuli → ℂ`

**injective**: the represented full-level complex quotient of the modular curve injects
into the complex points of the rational `j`-line.

The classical content is the elementary lattice computation: if `s ⟨1, τ'⟩ = ⟨1, τ⟩` then
writing `s = k₁ + k₂ τ` and `s τ' = k₃ + k₄ τ` gives an integral matrix, its inverse comes
from the expansions of `s⁻¹` and `s⁻¹ τ` in `⟨1, τ'⟩`, so `k₁ k₄ - k₂ k₃` is a unit and
`τ' = (k₄ τ + k₃)/(k₁ + k₂ τ)` is the Möbius image of `τ` under an actual element of
`GL₂(ℤ)`.

Surjectivity of the uniformization map is not claimed.

Main results:

* `rationalHodgeRel_of_isHomothetic` — homothetic period lattices come from
  `GL₂(ℤ)`-related Hodge points;
* `gl2ZHatLevelPeriodLatticeModuliClass_injective`;
* `gl2ZHatLevelJInvariant_injective` and `gl2ZHatLevelJLinePoint_injective`.
-/

namespace VasiuICM
namespace StandardModularLatticeHomothetyRigidity

open ModularCurveShimura
open StandardModularHodgePeriod
open StandardModularEllipticLattice
open StandardModularEllipticLatticeModuli
open StandardModularFullLevelComplexReduction
open StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer
open StandardModularPeriodLatticeQuotient
open StandardModularPeriodCoordinate
open StandardModularJLine
open StandardModularPeriodJInvariant
open StandardModularLatticeJRigidity

/-! ### Uniqueness of integral coordinates -/

/-- The coefficients of an integral combination of `1` and a non-real complex number are
unique. -/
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

/-- A represented Hodge point is determined by its period coordinate. -/
theorem hodgeDomain_eq_of_period_eq {J J' : HodgeDomain} (h : period J = period J') :
    J = J' := by
  have h1 : ((J.1 : StandardModularPeriodCoordinate.HodgeMatrix)) =
      ((J'.1 : StandardModularPeriodCoordinate.HodgeMatrix)) := by
    rw [← coordinateMatrix_period J, ← coordinateMatrix_period J', h]
  exact Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => congrFun (congrFun h1 i) j)

/-! ### Homothety of period lattices is the integral action -/

/-- If the period lattices of two represented Hodge points are homothetic, the points are
related by the exact represented rational relation, i.e. by an actual `GL₂(ℤ)` matrix. -/
theorem rationalHodgeRel_of_isHomothetic {J J' : HodgeDomain}
    (h : IsHomothetic (periodPair J) (periodPair J')) : rationalHodgeRel J J' := by
  obtain ⟨s, hs, hmem⟩ := h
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
  refine (rationalHodgeRel_iff_exists_integralMatrixPoint J J').mpr ⟨z, ?_⟩
  rw [hJ']
  rfl

/-! ### Injectivity of the uniformization chain -/

/-- The period-lattice class is injective on the exact rational Hodge quotient. -/
theorem rationalHodgePeriodLatticeModuliClass_injective :
    Function.Injective rationalHodgePeriodLatticeModuliClass := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ J =>
    induction y using Quotient.inductionOn with
    | _ J' =>
      rw [rationalHodgePeriodLatticeModuliClass_mk,
        rationalHodgePeriodLatticeModuliClass_mk] at h
      exact Quotient.sound (rationalHodgeRel_of_isHomothetic (Quotient.exact h))

/-- The period-lattice class is injective on the represented full-level complex
quotient. -/
theorem gl2ZHatLevelPeriodLatticeModuliClass_injective :
    Function.Injective fullLevelPeriodLatticeModuliClass := by
  intro x y h
  have hrat : fullToRationalHodgeQuotient x = fullToRationalHodgeQuotient y :=
    rationalHodgePeriodLatticeModuliClass_injective h
  rw [← fullToRationalHodgeQuotient_toFull x, ← fullToRationalHodgeQuotient_toFull y, hrat]

/-- **The `j`-invariant separates the points of the represented full-level complex
modular quotient.** -/
theorem gl2ZHatLevelJInvariant_injective : Function.Injective gl2ZHatLevelJInvariant :=
  fun _ _ h => gl2ZHatLevelPeriodLatticeModuliClass_injective (latticeJInvariant_injective h)

/-- **The represented full-level complex modular quotient injects into the complex points
of the rational `j`-line.** -/
theorem gl2ZHatLevelJLinePoint_injective : Function.Injective gl2ZHatLevelJLinePoint := by
  intro x y h
  refine gl2ZHatLevelPeriodLatticeModuliClass_injective (moduliClass_injective ?_)
  have := congrArg complexPointsEquivModuli h
  simpa [gl2ZHatLevelJLinePoint, jLinePoint] using! this

end StandardModularLatticeHomothetyRigidity
end VasiuICM
