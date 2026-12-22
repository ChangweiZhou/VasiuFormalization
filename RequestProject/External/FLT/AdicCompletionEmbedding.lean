import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.RamificationInertia.Basic

/-!
# Valuation restriction and completion embeddings

Adapted from the ideal-factorization proof in the Anthropic FLT snapshot
aa2d8b34692b16c70f699536de0d8e75b9a3e9ef,
Definitions/Def_DedekindDomain_IntegralClosure.lean, and the continuity argument
in Definitions/Def_DedekindDomain_Completion_BaseChange.lean.
See third_party/fermats-last-theorem for license and source provenance.

The prime downstairs is the actual contraction of the prime upstairs.
Factorization of extended ideals proves the ramification exponent formula.
This gives a continuous embedding of the fraction fields and a map between
their actual adic completions, preserving and reflecting integrality.
No completion comparison or valuation formula is assumed.
-/

noncomputable section
open scoped Classical
open scoped WithZero
open IsDedekindDomain
namespace VasiuICM.CMValuationBaseChange
variable {A B : Type*} [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Algebra A B]
  (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  (hvw : Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal)
  (hAB : Function.Injective (algebraMap A B))

include hvw hAB

theorem count_factors_map (I : Ideal A) :
    (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map (algebraMap A B) I)).factors =
    Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal *
      (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  classical
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    rw [Associates.mk_zero, Ideal.zero_eq_bot, Ideal.map_bot, ← Ideal.zero_eq_bot,
      Associates.mk_zero]
    simp [Associates.count, Associates.factors_zero, w.associates_irreducible,
      v.associates_irreducible, Associates.bcount]
  | h₂ I hI =>
    obtain rfl : I = ⊤ := by simpa using! hI
    simp only [Ideal.map_top]
    simp only [← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one]
    rw [Associates.count_zero w.associates_irreducible,
      Associates.count_zero v.associates_irreducible, mul_zero]
  | h₃ I p hI hp IH =>
    simp only [Ideal.map_mul, ← Associates.mk_mul_mk]
    have hp_bot : p ≠ ⊥ := hp.ne_zero
    have hp_bot' := (Ideal.map_eq_bot_iff_of_injective hAB).not.mpr hp_bot
    have hI_bot := (Ideal.map_eq_bot_iff_of_injective hAB).not.mpr hI
    rw [Associates.count_mul (Associates.mk_ne_zero.mpr hp_bot) (Associates.mk_ne_zero.mpr hI)
      v.associates_irreducible, Associates.count_mul (Associates.mk_ne_zero.mpr hp_bot')
      (Associates.mk_ne_zero.mpr hI_bot) w.associates_irreducible]
    simp only [IH, mul_add]
    congr 1
    by_cases hw : v.asIdeal = p
    · have hi : Irreducible (Associates.mk p) := Associates.irreducible_mk.mpr hp.irreducible
      rw [hw, Associates.factors_self hi, Associates.count_some hi]
      simp only [Multiset.nodup_singleton, Multiset.mem_singleton, Multiset.count_eq_one_of_mem,
        mul_one]
      rw [count_associates_factors_eq hp_bot' w.2 w.3,
        Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count hp_bot' w.2 w.3]
    · have hz : (Associates.mk v.asIdeal).count (Associates.mk p).factors = 0 :=
        Associates.count_eq_zero_of_ne v.associates_irreducible
          (Associates.irreducible_mk.mpr hp.irreducible)
          (by rwa [ne_eq, Associates.mk_eq_mk_iff_associated, associated_iff_eq])
      rw [hz, mul_zero, eq_comm]
      by_contra H
      rw [eq_comm, ← ne_eq, Associates.count_ne_zero_iff_dvd hp_bot' w.irreducible,
        Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hvw] at H
      exact hw (((Ideal.isPrime_of_prime hp).isMaximal hp_bot).eq_of_le v.2.ne_top H).symm

omit [IsDedekindDomain A] in
theorem ramification_ne_zero :
    Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective hAB).not.mpr v.3) w.2
    (by rw [← hvw]; exact Ideal.map_comap_le)

theorem intValuation_restrict (x : A) :
    v.intValuation x ^ Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal =
      w.intValuation (algebraMap A B x) := by
  classical
  have he := ramification_ne_zero v w hvw hAB
  by_cases hx : x = 0
  · simp [hx, he]
  change (ite _ _ _) ^ _ = ite _ _ _
  rw [map_eq_zero_iff _ hAB, if_neg hx, if_neg hx, ← Set.image_singleton, ← Ideal.map_span,
    count_factors_map v w hvw hAB]
  rw [← WithZero.exp_nsmul]
  congr 1
  simp only [nsmul_eq_mul, Nat.cast_mul]
  ring

variable (F L : Type*) [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra A L]
  [IsScalarTower A F L] [IsScalarTower A B L]

theorem valuation_restrict (x : F) :
    v.valuation F x ^ Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal =
      w.valuation L (algebraMap F L x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  rw [map_div₀, map_div₀, div_pow]
  simp only [← IsScalarTower.algebraMap_apply A F L,
    IsScalarTower.algebraMap_apply A B L, v.valuation_of_algebraMap,
    w.valuation_of_algebraMap, intValuation_restrict v w hvw hAB, map_div₀]

theorem continuous_valued_embedding :
    Continuous (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L))) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro gamma _
  let e := Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal
  have he : (0 : ℤ) < e := by
    exact_mod_cast Nat.pos_of_ne_zero (ramification_ne_zero v w hvw hAB)
  refine ⟨Units.mk0 (WithZero.exp (WithZero.log (gamma : ℤᵐ⁰) / e))
    WithZero.exp_ne_zero, trivial, ?_⟩
  intro x hx
  change v.valuation F x < WithZero.exp (WithZero.log (gamma : ℤᵐ⁰) / e) at hx
  change w.valuation L (algebraMap F L x) < (gamma : ℤᵐ⁰)
  rw [← valuation_restrict v w hvw hAB F L]
  by_cases hx0 : x = 0
  · simp [hx0, ramification_ne_zero v w hvw hAB]
  have hvx : v.valuation F x ≠ 0 := (v.valuation F).ne_zero_iff.mpr hx0
  rw [← WithZero.log_lt_log hvx WithZero.exp_ne_zero, WithZero.log_exp] at hx
  rw [← WithZero.log_lt_log (pow_ne_zero _ hvx) gamma.ne_zero,
    WithZero.log_pow, nsmul_eq_mul]
  change (e : ℤ) * WithZero.log (v.valuation F x) < _
  rw [mul_comm]
  exact Int.mul_lt_of_lt_ediv he hx

def completionEmbedding : v.adicCompletion F →+* w.adicCompletion L :=
  UniformSpace.Completion.mapRingHom
    (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)))
    (continuous_valued_embedding v w hvw hAB F L)

theorem completionEmbedding_coe (x : WithVal (v.valuation F)) :
    completionEmbedding v w hvw hAB F L x =
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)) x :
        w.adicCompletion L) :=
  UniformSpace.Completion.mapRingHom_coe _ x

theorem completionEmbedding_continuous :
    Continuous (completionEmbedding v w hvw hAB F L) :=
  UniformSpace.Completion.continuous_map

open WithZeroTopology in
theorem completionEmbedding_valuation (x : v.adicCompletion F) :
    Valued.v (completionEmbedding v w hvw hAB F L x) =
      Valued.v x ^ Ideal.ramificationIdx (algebraMap A B) v.asIdeal w.asIdeal := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (Valued.continuous_valuation.comp
      (completionEmbedding_continuous v w hvw hAB F L))
      (Valued.continuous_valuation.pow _)) ?_
  intro a
  rw [completionEmbedding_coe, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply]
  exact (valuation_restrict v w hvw hAB F L a).symm

theorem completionEmbedding_integral_iff (x : v.adicCompletion F) :
    completionEmbedding v w hvw hAB F L x ∈ w.adicCompletionIntegers L ↔
      x ∈ v.adicCompletionIntegers F := by
  change Valued.v (completionEmbedding v w hvw hAB F L x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [completionEmbedding_valuation v w hvw hAB F L]
  exact pow_le_one_iff (ramification_ne_zero v w hvw hAB)


end VasiuICM.CMValuationBaseChange
