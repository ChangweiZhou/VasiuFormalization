import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Numerical regularity at the generic point of the special fibre of the
one-variable affine line over a DVR. This is one actual prime case, not a
supplied regularity premise and not the full polynomial-local theorem. -/
noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM

variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- A uniformizer gives the exact number of generators of the DVR maximal ideal. -/
theorem dvr_maximalIdeal_spanFinrank : (maximalIdeal O).spanFinrank = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [hπ.maximalIdeal_eq]
  exact Submodule.spanFinrank_singleton hπ.ne_zero

/-- The contracted prime is the generic point of the special fibre:
`q = m_O[ X ]`. Its localization satisfies the numerical regular-local criterion. -/
theorem dvrPolynomial_verticalGenericPoint_generator_height_eq
    (q : Ideal O[X]) [q.IsPrime]
    (hq : q = (maximalIdeal O).map Polynomial.C) :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime q)).height := by
  have hqheight : q.height = 1 := by
    rw [hq, Polynomial.height_map_C]
    exact IsPrincipalIdealRing.height_eq_one_of_isMaximal
      (maximalIdeal O) (IsDiscreteValuationRing.not_isField O)
  have hlocheight : (maximalIdeal (Localization.AtPrime q)).height = 1 := by
    have h := IsLocalization.height_comap q.primeCompl
      (maximalIdeal (Localization.AtPrime q))
    rw [Localization.AtPrime.comap_maximalIdeal] at h
    exact h.symm.trans hqheight
  have hqgen : q.spanFinrank ≤ 1 := by
    rw [hq, ← dvr_maximalIdeal_spanFinrank O]
    exact Ideal.spanFinrank_map_le_of_fg Polynomial.C
      (maximalIdeal O).fg_of_isNoetherianRing
  have hlocgen : (maximalIdeal (Localization.AtPrime q)).spanFinrank ≤ 1 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact (Ideal.spanFinrank_map_le_of_fg (algebraMap O[X] (Localization.AtPrime q))
      q.fg_of_isNoetherianRing).trans hqgen
  apply le_antisymm
  · rw [hlocheight]
    exact_mod_cast hlocgen
  · exact Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top

/-- The zero prime case has zero generators and zero height. -/
theorem polynomial_zeroPrime_generator_height_eq
    (q : Ideal O[X]) [q.IsPrime] (hq : q = ⊥) :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime q)).height := by
  have hm : maximalIdeal (Localization.AtPrime q) = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    simpa only [Ideal.map_bot] using! congrArg
      (Ideal.map (algebraMap O[X] (Localization.AtPrime q))) hq
  rw [hm, Submodule.spanFinrank_bot, Ideal.height_bot]
  rfl

end VasiuICM
#print axioms VasiuICM.dvr_maximalIdeal_spanFinrank
#print axioms VasiuICM.dvrPolynomial_verticalGenericPoint_generator_height_eq
#print axioms VasiuICM.polynomial_zeroPrime_generator_height_eq
