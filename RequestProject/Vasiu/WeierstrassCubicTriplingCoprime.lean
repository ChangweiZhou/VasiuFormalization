import RequestProject.Foundations.TripleFormulaChecks
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Coprimality of the actual tripling numerator and denominator

For `y² + a₁xy + a₃y = x³`, an explicit integral Bézout certificate gives
`U ψ₃ + V N = (a₃³ (a₁³ - 27a₃))²`. Consequently the actual polynomials
`TripleFormula.psi3` and `TripleFormula.npoly` generate the unit ideal over
every coefficient ring where the discriminant is a unit. No resultant,
root-exclusion hypothesis, or restriction on the characteristic is needed.
-/

namespace VasiuICM.WeierstrassCubic

universe u
variable {A : Type u} [CommRing A]

/-- The coefficient of `ψ₃` in the integral tripling Bézout identity. -/
def triplingBezoutPsi (a1 a3 x : A) : A :=
  -a1 ^ 7 * a3 ^ 3 + 60 * a1 ^ 4 * a3 ^ 4 - 999 * a1 * a3 ^ 5 +
    (12 * a1 ^ 5 * a3 ^ 3 - 603 * a1 ^ 2 * a3 ^ 4) * x +
    (3 * a1 ^ 6 * a3 ^ 2 - 252 * a1 ^ 3 * a3 ^ 3 - 981 * a3 ^ 4) * x ^ 2 +
    (a1 ^ 7 * a3 - 102 * a1 ^ 4 * a3 ^ 2 + 1143 * a1 * a3 ^ 3) * x ^ 3 +
    (-15 * a1 ^ 5 * a3 + 1110 * a1 ^ 2 * a3 ^ 2) * x ^ 4 +
    (129 * a1 ^ 3 * a3 + 6057 * a3 ^ 2) * x ^ 5 +
    (-a1 ^ 4 + 1494 * a1 * a3) * x ^ 6 + 21 * a1 ^ 2 * x ^ 7 - 252 * x ^ 8

/-- The coefficient of `N` in the integral tripling Bézout identity. -/
def triplingBezoutN (a1 a3 x : A) : A :=
  a1 ^ 6 - 54 * a1 ^ 3 * a3 + 729 * a3 ^ 2 +
    (-18 * a1 ^ 4 + 810 * a1 * a3) * x + 189 * a1 ^ 2 * x ^ 2 + 756 * x ^ 3

/-- A universal integral certificate involving the actual tripling polynomials. -/
theorem tripling_bezout_identity (a1 a3 x : A) :
    triplingBezoutPsi a1 a3 x * TripleFormula.psi3 a1 a3 x +
      triplingBezoutN a1 a3 x * TripleFormula.npoly a1 a3 x =
        (a3 ^ 3 * (a1 ^ 3 - 27 * a3)) ^ 2 := by
  unfold triplingBezoutPsi triplingBezoutN TripleFormula.npoly TripleFormula.psi3
  ring

/-- Unit discriminant makes the actual numerator and division polynomial coprime. -/
theorem tripling_psi3_npoly_isCoprime (a1 a3 x : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    IsCoprime (TripleFormula.psi3 a1 a3 x) (TripleFormula.npoly a1 a3 x) := by
  obtain ⟨d, hd⟩ := (hΔ.pow 2).exists_left_inv
  refine ⟨d * triplingBezoutPsi a1 a3 x, d * triplingBezoutN a1 a3 x, ?_⟩
  calc
    d * triplingBezoutPsi a1 a3 x * TripleFormula.psi3 a1 a3 x +
        d * triplingBezoutN a1 a3 x * TripleFormula.npoly a1 a3 x =
      d * (triplingBezoutPsi a1 a3 x * TripleFormula.psi3 a1 a3 x +
        triplingBezoutN a1 a3 x * TripleFormula.npoly a1 a3 x) := by ring
    _ = 1 := by rw [tripling_bezout_identity, hd]

/-- The two actual polynomials generate the unit ideal in any commutative ring. -/
theorem tripling_psi3_npoly_span_eq_top (a1 a3 x : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    Ideal.span ({TripleFormula.psi3 a1 a3 x, TripleFormula.npoly a1 a3 x} : Set A) =
      ⊤ := by
  apply Ideal.eq_top_of_isUnit_mem _ _ (hΔ.pow 2)
  exact Ideal.mem_span_pair.mpr
    ⟨triplingBezoutPsi a1 a3 x, triplingBezoutN a1 a3 x,
      tripling_bezout_identity a1 a3 x⟩

/-- In particular there is no common zero over any nonzero coefficient ring. -/
theorem tripling_psi3_npoly_ne_zero [Nontrivial A] (a1 a3 x : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    TripleFormula.psi3 a1 a3 x ≠ 0 ∨ TripleFormula.npoly a1 a3 x ≠ 0 :=
  (tripling_psi3_npoly_isCoprime a1 a3 x hΔ).ne_zero_or_ne_zero

/-- The cubic numerator relation transports coprimality from `N` to the
`y`-numerator. This algebraic step is independent of the proof of that relation. -/
theorem tripling_psi3_y_isCoprime_of_relation (a1 a3 x omega : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hΩ : omega ^ 2 + a1 * TripleFormula.npoly a1 a3 x *
        TripleFormula.psi3 a1 a3 x * omega +
        a3 * TripleFormula.psi3 a1 a3 x ^ 3 * omega =
          TripleFormula.npoly a1 a3 x ^ 3) :
    IsCoprime (TripleFormula.psi3 a1 a3 x) omega := by
  have hc := (tripling_psi3_npoly_isCoprime a1 a3 x hΔ).pow_right (n := 3)
  have hf : TripleFormula.npoly a1 a3 x ^ 3 =
      omega * (omega + a1 * TripleFormula.npoly a1 a3 x *
        TripleFormula.psi3 a1 a3 x + a3 * TripleFormula.psi3 a1 a3 x ^ 3) := by
    rw [← hΩ]
    ring
  rw [hf] at hc
  exact hc.of_mul_right_left

/-- Once the cubic numerator relation has been proved, the actual projective
tripling coordinates generate the unit ideal. -/
theorem tripling_coordinates_span_eq_top_of_relation (a1 a3 x omega : A)
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))
    (hΩ : omega ^ 2 + a1 * TripleFormula.npoly a1 a3 x *
        TripleFormula.psi3 a1 a3 x * omega +
        a3 * TripleFormula.psi3 a1 a3 x ^ 3 * omega =
          TripleFormula.npoly a1 a3 x ^ 3) :
    Ideal.span ({TripleFormula.npoly a1 a3 x * TripleFormula.psi3 a1 a3 x,
      omega, TripleFormula.psi3 a1 a3 x ^ 3} : Set A) = ⊤ := by
  have hc := (tripling_psi3_y_isCoprime_of_relation a1 a3 x omega hΔ hΩ).symm.pow_right
    (n := 3)
  obtain ⟨u, v, huv⟩ := hc
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← huv]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.tripling_bezout_identity
#print axioms VasiuICM.WeierstrassCubic.tripling_psi3_npoly_isCoprime
#print axioms VasiuICM.WeierstrassCubic.tripling_psi3_npoly_span_eq_top
#print axioms VasiuICM.WeierstrassCubic.tripling_coordinates_span_eq_top_of_relation
