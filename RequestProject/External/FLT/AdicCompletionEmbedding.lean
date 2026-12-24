import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation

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
-- Mathlib Dec 2026: the classical ramification index this port uses is now the deprecated
-- primed definition (same meaning).
set_option linter.deprecated false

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
    Ideal.ramificationIdx' v.asIdeal w.asIdeal *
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
      rw [Ideal.count_associates_factors_eq hp_bot' w.2 w.3,
        Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hp_bot' w.2 w.3]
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
    Ideal.ramificationIdx' v.asIdeal w.asIdeal ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx'_ne_zero
    ((Ideal.map_eq_bot_iff_of_injective hAB).not.mpr v.3) w.2
    (by rw [← hvw]; exact Ideal.map_comap_le)

theorem intValuation_restrict (x : A) :
    v.intValuation x ^ Ideal.ramificationIdx' v.asIdeal w.asIdeal =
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
    v.valuation F x ^ Ideal.ramificationIdx' v.asIdeal w.asIdeal =
      w.valuation L (algebraMap F L x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  rw [map_div₀, map_div₀, div_pow]
  simp only [← IsScalarTower.algebraMap_apply A F L,
    IsScalarTower.algebraMap_apply A B L, v.valuation_of_algebraMap,
    w.valuation_of_algebraMap, intValuation_restrict v w hvw hAB, map_div₀]

theorem continuous_valued_embedding :
    Continuous (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L))) := by
  -- Mathlib v4.31.0 proves this as `uniformContinuous_algebraMap_liesOver`; the hypotheses
  -- `hvw` and `hAB` give its `LiesOver` and torsion-freeness assumptions.
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  haveI : Module.IsTorsionFree A B := Module.isTorsionFree_iff_algebraMap_injective.mpr hAB
  exact (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (A := A) (B := B) (K := F)
    (L := L) (v := v) (w := w)).continuous

-- Mathlib Dec 2026: `adicCompletion` is a one-field structure over the uniform completion, so the
-- embedding is the completion map transported along `HeightOneSpectrum.adicCompletion.equiv` on both sides.
def completionEmbedding : v.adicCompletion F →+* w.adicCompletion L :=
  (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)))
      (continuous_valued_embedding v w hvw hAB F L)).comp (HeightOneSpectrum.adicCompletion.equiv F v).toRingHom)

theorem completionEmbedding_coe (x : WithVal (v.valuation F)) :
    completionEmbedding v w hvw hAB F L x =
      (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)) x :
        w.adicCompletion L) :=
  congrArg HeightOneSpectrum.adicCompletion.ofCompletion
    (UniformSpace.Completion.mapRingHom_coe (continuous_valued_embedding v w hvw hAB F L) x)

theorem completionEmbedding_continuous :
    Continuous (completionEmbedding v w hvw hAB F L) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp (HeightOneSpectrum.adicCompletion.continuous_toCompletion F v))

open WithZeroTopology in
theorem completionEmbedding_valuation (x : v.adicCompletion F) :
    Valued.v (completionEmbedding v w hvw hAB F L x) =
      Valued.v x ^ Ideal.ramificationIdx' v.asIdeal w.asIdeal := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.adicCompletion.ofCompletion_surjective F v x
  refine UniformSpace.Completion.induction_on y
    (isClosed_eq (((Valued.continuous_valuation_of_surjective
        (HeightOneSpectrum.valuedAdicCompletion_surjective (K := L) w)).comp
      (completionEmbedding_continuous v w hvw hAB F L)).comp
        (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F v))
      (((Valued.continuous_valuation_of_surjective
        (HeightOneSpectrum.valuedAdicCompletion_surjective (K := F) v)).pow _).comp
          (HeightOneSpectrum.adicCompletion.continuous_ofCompletion F v))) ?_
  intro a
  have h := completionEmbedding_coe v w hvw hAB F L a
  change Valued.v (completionEmbedding v w hvw hAB F L (a : v.adicCompletion F)) =
    Valued.v (a : v.adicCompletion F) ^ _
  rw [h]
  change Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion
      ((algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)) a :
        (w.valuation L).Completion)) : w.adicCompletion L) =
    Valued.v (HeightOneSpectrum.adicCompletion.ofCompletion (a : (v.valuation F).Completion) : v.adicCompletion F) ^ _
  rw [HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply, HeightOneSpectrum.adicCompletion.valued_ofCompletion_apply,
    Valued.valuedCompletion_apply, Valued.valuedCompletion_apply]
  exact (valuation_restrict v w hvw hAB F L a.ofVal).symm

theorem completionEmbedding_integral_iff (x : v.adicCompletion F) :
    completionEmbedding v w hvw hAB F L x ∈ w.adicCompletionIntegers L ↔
      x ∈ v.adicCompletionIntegers F := by
  change Valued.v (completionEmbedding v w hvw hAB F L x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [completionEmbedding_valuation v w hvw hAB F L]
  exact pow_le_one_iff (ramification_ne_zero v w hvw hAB)


end VasiuICM.CMValuationBaseChange
