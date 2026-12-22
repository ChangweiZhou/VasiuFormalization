import RequestProject.Reuse.PrimeHeightCompat
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! The original localization of O[X] at a prime over zero is a localization
of Frac(O)[X]. This gives its numerical regular-local criterion without a
regularity premise. The generic-fibre argument only needs O to be a domain. -/
noncomputable section
open Polynomial IsLocalRing
namespace VasiuICM.PolynomialGenericFibre

/-- Principal ideals descend along the actual localization presentation. -/
theorem localization_principal (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    [IsPrincipalIdealRing R] : IsPrincipalIdealRing S := by
  constructor
  intro J
  rw [← IsLocalization.map_comap M S J]
  exact (inferInstance : (J.comap (algebraMap R S)).IsPrincipal).map_ringHom
    (algebraMap R S)

/-- Both the field and the one-dimensional cases are included. -/
theorem localPID_generator_height (A : Type*) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsPrincipalIdealRing A] :
    ((maximalIdeal A).spanFinrank : ℕ∞) = (maximalIdeal A).height := by
  classical
  let m : Ideal A := maximalIdeal A
  change (m.spanFinrank : ℕ∞) = m.height
  by_cases hm : m = ⊥
  · simp [hm, Ideal.height_bot]
  have hg : Submodule.IsPrincipal.generator m ≠ 0 := by
    intro hg
    apply hm
    rw [← Ideal.span_singleton_generator m, hg, Ideal.span_singleton_eq_bot.mpr rfl]
  have hrank : m.spanFinrank = 1 := by
    rw [← Ideal.span_singleton_generator m]
    exact Submodule.spanFinrank_singleton hg
  apply le_antisymm
  · rw [hrank]
    have h := Ideal.primeHeight_add_one_le_of_lt
      (I := (⊥ : Ideal A)) (J := m) (bot_lt_iff_ne_bot.mpr hm)
    simpa only [← Ideal.height_eq_primeHeight, Ideal.height_bot, zero_add,
      Nat.cast_one] using h
  · exact Ideal.height_le_spanFinrank m (maximalIdeal.isMaximal A).ne_top

section GenericFibre
variable (O : Type*) [CommRing O] [IsDomain O]
attribute [local instance] Polynomial.algebra
private abbrev constantDenominators : Submonoid O[X] :=
  (nonZeroDivisors O).map (Polynomial.C : O →+* O[X])

local instance polynomialFractionLocalization :
    IsLocalization (constantDenominators O) (FractionRing O)[X] :=
  Polynomial.isLocalization (nonZeroDivisors O) (FractionRing O)

variable (q : Ideal O[X]) [q.IsPrime]
def genericPrime (_hq : q.comap Polynomial.C = ⊥) : Ideal (FractionRing O)[X] :=
  q.map (algebraMap O[X] (FractionRing O)[X])

variable (hq : q.comap Polynomial.C = ⊥)
include hq

theorem constants_disjoint : Disjoint (constantDenominators O : Set O[X]) (q : Set O[X]) := by
  apply Set.disjoint_left.mpr
  intro f hf hfq
  obtain ⟨a, ha, rfl⟩ := hf
  have ha0 : a = 0 := by
    have ham : a ∈ q.comap Polynomial.C := hfq
    rw [hq] at ham
    exact ham
  exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ha0

local instance genericPrime_isPrime : (genericPrime O q hq).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (constantDenominators O) (FractionRing O)[X] q inferInstance
    (constants_disjoint O q hq)

theorem genericPrime_comap : (genericPrime O q hq).comap (algebraMap O[X] (FractionRing O)[X]) = q :=
  IsLocalization.comap_map_of_isPrime_disjoint (constantDenominators O) (FractionRing O)[X] inferInstance
    (constants_disjoint O q hq)

/-- Exact O[X]-algebra comparison, not a replacement of the original local ring. -/
def genericFibreLocalEquiv : Localization.AtPrime q ≃ₐ[O[X]] Localization.AtPrime (genericPrime O q hq) := by
  letI : IsLocalization.AtPrime (Localization.AtPrime (genericPrime O q hq)) q := by
    have hloc := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (constantDenominators O) (Localization.AtPrime (genericPrime O q hq))
        (genericPrime O q hq)
    simpa only [genericPrime_comap O q hq] using! hloc
  exact IsLocalization.algEquiv q.primeCompl _ _

theorem genericFibreLocalEquiv_algebraMap (f : O[X]) :
    genericFibreLocalEquiv O q hq (algebraMap O[X] (Localization.AtPrime q) f) =
      algebraMap O[X] (Localization.AtPrime (genericPrime O q hq)) f :=
  (genericFibreLocalEquiv O q hq).commutes f

/-- The original generic-fibre localization is a PID, by the explicit comparison. -/
theorem genericFibreLocal_principal : IsPrincipalIdealRing (Localization.AtPrime q) := by
  letI : IsPrincipalIdealRing (Localization.AtPrime (genericPrime O q hq)) :=
    localization_principal (FractionRing O)[X] (Localization.AtPrime (genericPrime O q hq)) (genericPrime O q hq).primeCompl
  exact IsPrincipalIdealRing.of_surjective
    (genericFibreLocalEquiv O q hq).symm.toRingHom
    (genericFibreLocalEquiv O q hq).symm.surjective

/-- Numerical regularity for the actual q-localization, with only contraction zero. -/
theorem genericFibreLocal_generator_height :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : ℕ∞) =
      (maximalIdeal (Localization.AtPrime q)).height := by
  letI := genericFibreLocal_principal O q hq
  exact localPID_generator_height (Localization.AtPrime q)

end GenericFibre
end VasiuICM.PolynomialGenericFibre
#print axioms VasiuICM.PolynomialGenericFibre.localPID_generator_height
#print axioms VasiuICM.PolynomialGenericFibre.genericFibreLocalEquiv
#print axioms VasiuICM.PolynomialGenericFibre.genericFibreLocal_generator_height
