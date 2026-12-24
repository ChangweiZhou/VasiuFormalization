import Mathlib.NumberTheory.RamificationInertia.Basic
import RequestProject.External.FLT.AdicCompletionEmbedding
import RequestProject.External.FLT.AdicWeakApproximation

/-!
# Lower bound for the local degree: `e · f ≤ [L_w : F_v]`

This file proves the **local degree bound** needed for injectivity of the local
decomposition `L ⊗_F F_v → ∏_{w ∣ v} L_w` (`CURRENT_FRONTIER.md`: *"Then prove
injectivity by the local dimension sum"*).  Informally it is the classical
inequality of algebraic number theory

  `e(w|v) · f(w|v) ≤ [L_w : F_v]`,

proved by exhibiting `e · f` elements of `L_w` linearly independent over `F_v`:
the products `b_i · π^j`, where `b_1, …, b_f ∈ B` reduce to an `A/v`-basis of
`B/w` and `π` is a uniformizer at `w`.

Everything is stated for the actual objects: adic completions of Dedekind
domains, the completion embeddings of
`RequestProject/External/FLT/AdicCompletionEmbedding.lean`, and the
approximation theorems of
`RequestProject/External/FLT/AdicWeakApproximation.lean`.  Linear independence
over `F_v` is expressed concretely, through the completion embedding, so that no
`Module` instance has to be installed on `L_w` in the statements.
-/

noncomputable section

set_option maxHeartbeats 1000000
-- Mathlib Dec 2026: `ramificationIdx'`/`inertiaDeg'` keep this file's (v4.28) meaning.
set_option linter.deprecated false

open IsDedekindDomain
open scoped WithZero

namespace VasiuICM.AdicLocalDegree

variable {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A] [IsDedekindDomain B]
  [Algebra A B] (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  (hvw : Ideal.comap (algebraMap A B) w.asIdeal = v.asIdeal)
  (hAB : Function.Injective (algebraMap A B))
  (F L : Type*) [Field F] [Field L] [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L] [Algebra F L] [Algebra A L]
  [IsScalarTower A F L] [IsScalarTower A B L]

/-- The valuation of the image of a ring element in the completion is its
`w`-adic integral valuation. -/
theorem valuation_algebraMap_adicCompletion (x : B) :
    Valued.v (algebraMap B (w.adicCompletion L) x) = w.intValuation x := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := B) (K := L) (v := w)
    (algebraMap B L x)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h
  exact h

/-- The valuation of the image of a base-ring element in the completion of `F`. -/
theorem valuation_algebraMap_base (a : A) :
    Valued.v (algebraMap A (v.adicCompletion F) a) = v.intValuation a := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := A) (K := F) (v := v)
    (algebraMap A F a)
  rw [HeightOneSpectrum.valuation_of_algebraMap] at h
  exact h

/-- Elements of `B` are integral in the completion of `L` at `w`. -/
theorem valuation_algebraMap_le_one (x : B) :
    Valued.v (algebraMap B (w.adicCompletion L) x) ≤ 1 := by
  rw [valuation_algebraMap_adicCompletion w L x]
  exact w.intValuation_le_one x

include hvw hAB in
/-- The completion embedding `F_v → L_w` is compatible with the two images of
the base ring `A`. -/
theorem completionEmbedding_algebraMap (a : A) :
    VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L
      (algebraMap A (v.adicCompletion F) a) =
      algebraMap B (w.adicCompletion L) (algebraMap A B a) := by
  have h1 : algebraMap A (v.adicCompletion F) a =
      (((WithVal.equiv (v.valuation F)).symm (algebraMap A F a)) : v.adicCompletion F) := rfl
  rw [h1, VasiuICM.CMValuationBaseChange.completionEmbedding_coe]
  show (((WithVal.equiv (w.valuation L)).symm (algebraMap F L (algebraMap A F a))) : w.adicCompletion L) = _
  rw [← IsScalarTower.algebraMap_apply A F L, IsScalarTower.algebraMap_apply A B L]
  rfl

include hvw hAB in
/-- **Residue-lift step.**  If `b_1, …, b_n ∈ B` have `A/v`-linearly independent
classes in `B/w` (expressed by `hb`), and `c_1, …, c_n` are integral elements of
`F_v` at least one of which is a unit, then `∑ c_i b_i` is a unit of `L_w`.

This is the classical statement that residue classes lift to units, here proved
from the approximation theorem for the completion of the base. -/
theorem valuation_sum_eq_one {n : ℕ} (b : Fin n → B)
    (hb : ∀ a : Fin n → A, (∑ i, algebraMap A B (a i) * b i) ∈ w.asIdeal → ∀ i, a i ∈ v.asIdeal)
    (c : Fin n → v.adicCompletion F) (hc1 : ∀ i, Valued.v (c i) ≤ 1)
    (i0 : Fin n) (hc0 : Valued.v (c i0) = 1) :
    Valued.v (∑ i, VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L (c i) *
      algebraMap B (w.adicCompletion L) (b i)) = 1 := by
  classical
  set ce := VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L with hce
  choose a ha using fun i =>
    VasiuICM.CMIntegralApproximation.approximate_completion_integer v F (c i) (hc1 i) 1
  set al : Fin n → v.adicCompletion F := fun i => algebraMap A (v.adicCompletion F) (a i) with hal
  have hsmall : ∀ i, Valued.v (al i - c i) < 1 := by
    intro i
    simpa using! ha i
  have hval_al : ∀ i, Valued.v (al i) = v.intValuation (a i) := by
    intro i
    exact valuation_algebraMap_base v F (a i)
  have ha0 : a i0 ∉ v.asIdeal := by
    have hne : Valued.v (al i0 - c i0) ≠ Valued.v (c i0) := by
      rw [hc0]; exact ne_of_lt (hsmall i0)
    have hsum : Valued.v (al i0 - c i0 + c i0) = max (Valued.v (al i0 - c i0)) (Valued.v (c i0)) :=
      Valuation.map_add_of_distinct_val _ hne
    rw [sub_add_cancel, hc0, max_eq_right (le_of_lt (hsmall i0))] at hsum
    have hone : v.intValuation (a i0) = 1 := by rw [← hval_al i0, hsum]
    intro hmem
    exact absurd ((v.intValuation_lt_one_iff_mem _).2 hmem) (by rw [hone]; exact lt_irrefl 1)
  have hbeta : (∑ i, algebraMap A B (a i) * b i) ∉ w.asIdeal := fun h => ha0 (hb a h i0)
  set beta := ∑ i, algebraMap A B (a i) * b i with hbetadef
  have hval_beta : Valued.v (algebraMap B (w.adicCompletion L) beta) = 1 := by
    rw [valuation_algebraMap_adicCompletion w L beta]
    refine le_antisymm (w.intValuation_le_one beta) ?_
    by_contra hlt
    exact hbeta ((w.intValuation_lt_one_iff_mem _).1 (lt_of_not_ge hlt))
  have hdecomp : (∑ i, ce (c i) * algebraMap B (w.adicCompletion L) (b i)) =
      algebraMap B (w.adicCompletion L) beta +
        ∑ i, (ce (c i) - ce (al i)) * algebraMap B (w.adicCompletion L) (b i) := by
    rw [hbetadef, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← completionEmbedding_algebraMap v w hvw hAB F L (a i)]
    ring
  have hlt : Valued.v (∑ i, (ce (c i) - ce (al i)) *
      algebraMap B (w.adicCompletion L) (b i)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul, ← map_sub]
    have h1 : Valued.v (ce (c i - al i)) =
        Valued.v (c i - al i) ^ Ideal.ramificationIdx' v.asIdeal w.asIdeal :=
      VasiuICM.CMValuationBaseChange.completionEmbedding_valuation v w hvw hAB F L _
    have h2 : Valued.v (c i - al i) < 1 := by
      rw [← neg_sub, Valuation.map_neg]
      exact hsmall i
    have h3 : Valued.v (ce (c i - al i)) < 1 := by
      rw [h1]
      exact (pow_lt_one_iff
        (VasiuICM.CMValuationBaseChange.ramification_ne_zero v w hvw hAB)).mpr h2
    calc Valued.v (ce (c i - al i)) * Valued.v (algebraMap B (w.adicCompletion L) (b i))
        ≤ Valued.v (ce (c i - al i)) * 1 :=
          mul_le_mul_right (valuation_algebraMap_le_one w L (b i)) _
      _ < 1 := by rwa [mul_one]
  rw [hdecomp]
  have hne2 : Valued.v (algebraMap B (w.adicCompletion L) beta) ≠
      Valued.v (∑ i, (ce (c i) - ce (al i)) * algebraMap B (w.adicCompletion L) (b i)) := by
    rw [hval_beta]
    exact (ne_of_gt hlt)
  rw [Valuation.map_add_of_distinct_val _ hne2, hval_beta, max_eq_left (le_of_lt hlt)]

include hvw hAB in
/-- **Scaling step.**  For arbitrary coefficients in `F_v`, not all zero, the
valuation of `∑ c_i b_i` lies in the subgroup of `e`-th powers: it is
`exp (e · m)` for an integer `m`.  This is the classical statement that the
`F_v`-span of the residue lifts meets the value group only in the ramification
subgroup. -/
theorem exists_valuation_eq_exp {n : ℕ} (b : Fin n → B)
    (hb : ∀ a : Fin n → A, (∑ i, algebraMap A B (a i) * b i) ∈ w.asIdeal → ∀ i, a i ∈ v.asIdeal)
    (c : Fin n → v.adicCompletion F) (i1 : Fin n) (hc : c i1 ≠ 0) :
    ∃ m : ℤ, Valued.v (∑ i, VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L (c i)
        * algebraMap B (w.adicCompletion L) (b i)) =
      WithZero.exp ((Ideal.ramificationIdx' v.asIdeal w.asIdeal : ℤ) * m) := by
  classical
  set ce := VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L with hce
  set e := Ideal.ramificationIdx' v.asIdeal w.asIdeal with hedef
  set S : Finset (Fin n) := Finset.univ.filter (fun i => c i ≠ 0) with hSdef
  have hS : S.Nonempty := ⟨i1, by simp [hSdef, hc]⟩
  obtain ⟨i0, hi0S, hi0max⟩ :=
    S.exists_max_image (fun i => WithZero.log (Valued.v (c i))) hS
  have hci0 : c i0 ≠ 0 := by
    have := hi0S
    simp only [hSdef, Finset.mem_filter] at this
    exact this.2
  obtain ⟨pi, hpi⟩ := v.intValuation_exists_uniformizer
  set pF := algebraMap A (v.adicCompletion F) pi with hpFdef
  have hvalpF : Valued.v pF = WithZero.exp (-1 : ℤ) := by
    rw [hpFdef, valuation_algebraMap_base v F pi, hpi]
  have hpF0 : pF ≠ 0 := by
    intro h
    rw [h, map_zero] at hvalpF
    exact (WithZero.exp_ne_zero hvalpF.symm)
  set k0 : ℤ := WithZero.log (Valued.v (c i0)) with hk0
  set c' : Fin n → v.adicCompletion F := fun i => c i * pF ^ k0 with hc'def
  have hvalpow : Valued.v (pF ^ k0) = WithZero.exp (-k0) := by
    rw [map_zpow₀, hvalpF, ← WithZero.exp_zsmul]
    congr 1
    simp
  have hval_c' : ∀ i, Valued.v (c' i) ≤ 1 := by
    intro i
    rw [hc'def]
    simp only [map_mul, hvalpow]
    by_cases hci : c i = 0
    · simp [hci]
    · have hmem : i ∈ S := by simp [hSdef, hci]
      have hle : WithZero.log (Valued.v (c i)) ≤ k0 := hi0max i hmem
      have hval : Valued.v (c i) = WithZero.exp (WithZero.log (Valued.v (c i))) :=
        (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hci)).symm
      rw [hval, ← WithZero.exp_add]
      have : WithZero.log (Valued.v (c i)) + -k0 ≤ 0 := by omega
      calc WithZero.exp (WithZero.log (Valued.v (c i)) + -k0)
          ≤ WithZero.exp (0 : ℤ) := WithZero.exp_le_exp.mpr this
        _ = 1 := by simp
  have hval_c'0 : Valued.v (c' i0) = 1 := by
    rw [hc'def]
    simp only [map_mul, hvalpow]
    have hval : Valued.v (c i0) = WithZero.exp k0 :=
      (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hci0)).symm
    rw [hval, ← WithZero.exp_add]
    simp
  have hone := valuation_sum_eq_one v w hvw hAB F L b hb c' hval_c' i0 hval_c'0
  have hfactor : (∑ i, ce (c' i) * algebraMap B (w.adicCompletion L) (b i)) =
      ce (pF ^ k0) * ∑ i, ce (c i) * algebraMap B (w.adicCompletion L) (b i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc'def]
    simp only [map_mul]
    ring
  rw [hfactor, map_mul] at hone
  have hvalce : Valued.v (ce (pF ^ k0)) = WithZero.exp (-((e : ℤ) * k0)) := by
    rw [hce, VasiuICM.CMValuationBaseChange.completionEmbedding_valuation v w hvw hAB F L,
      hvalpow, ← WithZero.exp_nsmul]
    congr 1
    ring
  refine ⟨k0, ?_⟩
  rw [hvalce] at hone
  have hmul : WithZero.exp (-((e : ℤ) * k0)) * WithZero.exp ((e : ℤ) * k0) = 1 := by
    rw [← WithZero.exp_add]
    simp
  have h2 := congrArg (fun t => WithZero.exp ((e : ℤ) * k0) * t) hone
  rw [← mul_assoc, mul_comm (WithZero.exp ((e : ℤ) * k0)), hmul, one_mul, mul_one] at h2
  exact h2

/-- If one term of a finite sum has strictly the largest valuation, the
valuation of the sum is that of this term (nonarchimedean triangle equality). -/
theorem valuation_sum_eq_of_unique_max {R Gamma : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Gamma] (val : Valuation R Gamma) {kappa : Type*}
    (s : Finset kappa) (g : kappa → R) {j0 : kappa} (hj0 : j0 ∈ s)
    (hmax : ∀ j ∈ s, j ≠ j0 → val (g j) < val (g j0)) :
    val (∑ j ∈ s, g j) = val (g j0) := by
  classical
  rw [← Finset.add_sum_erase _ _ hj0]
  by_cases h0 : val (g j0) = 0
  · have hzero : ∀ j ∈ s.erase j0, val (g j) ≤ 0 := by
      intro j hj
      have hj' := hmax j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [h0] at hj'
      exact absurd hj' (not_lt_of_ge zero_le')
    have hs : val (∑ j ∈ s.erase j0, g j) ≤ 0 := Valuation.map_sum_le _ hzero
    have hle : val (g j0 + ∑ j ∈ s.erase j0, g j) ≤ 0 :=
      le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq h0) hs)
    rw [h0]
    exact le_antisymm hle zero_le'
  · have hlt : val (∑ j ∈ s.erase j0, g j) < val (g j0) :=
      Valuation.map_sum_lt _ h0 fun j hj =>
        hmax j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    rw [Valuation.map_add_of_distinct_val _ (ne_of_gt hlt), max_eq_left (le_of_lt hlt)]

include hvw hAB in
/-- **The `e · f` independent elements.**  If `b_1, …, b_n ∈ B` have
`A/v`-linearly independent classes in `B/w` (hypothesis `hb`) and `pi` is a
uniformizer at `w`, then the `n · e` products `b_i · pi^j` (`0 ≤ j < e`) are
linearly independent over `F_v` inside `L_w`, independence being expressed
through the completion embedding.  This is the classical `e · f ≤ [L_w : F_v]`
argument. -/
theorem coefficients_eq_zero_of_sum_eq_zero {n e : ℕ}
    (he : e = Ideal.ramificationIdx' v.asIdeal w.asIdeal)
    (b : Fin n → B)
    (hb : ∀ a : Fin n → A, (∑ i, algebraMap A B (a i) * b i) ∈ w.asIdeal → ∀ i, a i ∈ v.asIdeal)
    (pi : B) (hpi : w.intValuation pi = WithZero.exp (-1 : ℤ))
    (c : Fin n × Fin e → v.adicCompletion F)
    (hsum : ∑ p, VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L (c p) *
        (algebraMap B (w.adicCompletion L) (b p.1) *
          algebraMap B (w.adicCompletion L) pi ^ (p.2 : ℕ)) = 0) :
    ∀ p, c p = 0 := by
  classical
  have he0 : e ≠ 0 := by
    rw [he]
    exact VasiuICM.CMValuationBaseChange.ramification_ne_zero v w hvw hAB
  have hvalpiL : Valued.v (algebraMap B (w.adicCompletion L) pi) = WithZero.exp (-1 : ℤ) := by
    rw [valuation_algebraMap_adicCompletion w L pi, hpi]
  by_contra hcon
  push_neg at hcon
  obtain ⟨p1, hp1⟩ := hcon
  set y : Fin e → w.adicCompletion L :=
    fun j => ∑ i, VasiuICM.CMValuationBaseChange.completionEmbedding v w hvw hAB F L (c (i, j)) *
      algebraMap B (w.adicCompletion L) (b i) with hy
  have hsum2 : (∑ j : Fin e, y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ)) = 0 := by
    rw [← hsum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  set S : Finset (Fin e) := Finset.univ.filter (fun j => ∃ i, c (i, j) ≠ 0) with hSdef
  have hS : p1.2 ∈ S := by
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p1.1, by simpa using! hp1⟩
  have hval : ∀ j ∈ S, ∃ m : ℤ,
      Valued.v (y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ)) =
        WithZero.exp ((e : ℤ) * m - (j : ℤ)) := by
    intro j hj
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i1, hi1⟩ := hj
    obtain ⟨m, hm⟩ := exists_valuation_eq_exp v w hvw hAB F L b hb (fun i => c (i, j)) i1 hi1
    refine ⟨m, ?_⟩
    rw [map_mul, hy]
    simp only
    rw [hm, ← he, map_pow, hvalpiL, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    simp [sub_eq_add_neg]
  choose m hm using hval
  have hdistinct : ∀ (j : Fin e) (hj : j ∈ S) (j' : Fin e) (hj' : j' ∈ S), j ≠ j' →
      (e : ℤ) * m j hj - (j : ℤ) ≠ (e : ℤ) * m j' hj' - (j' : ℤ) := by
    intro j hj j' hj' hne heq
    have hdvd : (e : ℤ) ∣ ((j : ℤ) - (j' : ℤ)) := by
      refine ⟨m j hj - m j' hj', ?_⟩
      have : (e : ℤ) * m j hj - (j : ℤ) = (e : ℤ) * m j' hj' - (j' : ℤ) := heq
      linarith [this]
    have hjlt : (j : ℕ) < e := j.isLt
    have hj'lt : (j' : ℕ) < e := j'.isLt
    have hne' : (j : ℕ) ≠ (j' : ℕ) := fun h => hne (Fin.ext h)
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by
      have : |((j : ℤ) - (j' : ℤ))| < (e : ℤ) := by
        rw [abs_lt]
        constructor <;> [skip; skip] <;> omega
      exact this)
    omega
  obtain ⟨j0, hj0S, hj0max⟩ :=
    S.exists_max_image (fun j => if hj : j ∈ S then (e : ℤ) * m j hj - (j : ℤ) else 0) ⟨p1.2, hS⟩
  have hmaxlt : ∀ j ∈ S, j ≠ j0 →
      Valued.v (y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ)) <
        Valued.v (y j0 * algebraMap B (w.adicCompletion L) pi ^ ((j0 : ℕ))) := by
    intro j hj hne
    rw [hm j hj, hm j0 hj0S]
    have hle : (e : ℤ) * m j hj - (j : ℤ) ≤ (e : ℤ) * m j0 hj0S - (j0 : ℤ) := by
      have := hj0max j hj
      simpa [hj, hj0S] using! this
    have hne2 := hdistinct j hj j0 hj0S hne
    exact WithZero.exp_lt_exp.mpr (lt_of_le_of_ne hle hne2)
  have hzero : ∀ j ∉ S, y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ) = 0 := by
    intro j hj
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_not] at hj
    have hyj : y j = 0 := by
      rw [hy]
      simp only
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hj i, map_zero, zero_mul]
    rw [hyj, zero_mul]
  have hsumS : (∑ j ∈ S, y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ)) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero j hj]
    exact hsum2
  have hvalsum := valuation_sum_eq_of_unique_max
    (Valued.v : Valuation (w.adicCompletion L) ℤᵐ⁰) S
    (fun j => y j * algebraMap B (w.adicCompletion L) pi ^ (j : ℕ)) hj0S hmaxlt
  rw [hsumS, map_zero, hm j0 hj0S] at hvalsum
  exact WithZero.exp_ne_zero hvalsum.symm

omit [IsDedekindDomain B] in
include hvw in
/-- **Existence of residue lifts.**  There are `f = inertiaDeg v w` elements of
`B` whose classes are `A/v`-linearly independent in `B/w`, in the concrete form
used by the independence argument. -/
theorem exists_residue_lift (n : ℕ) (hn : n = Ideal.inertiaDeg' v.asIdeal w.asIdeal) :
    ∃ b : Fin n → B,
      ∀ a : Fin n → A, (∑ i, algebraMap A B (a i) * b i) ∈ w.asIdeal → ∀ i, a i ∈ v.asIdeal := by
  classical
  haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  letI : Field (A ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  rcases Nat.eq_zero_or_pos n with hz | hpos
  · subst hz
    exact ⟨fun i => i.elim0, fun a _ i => i.elim0⟩
  · have hfr : n = Module.finrank (A ⧸ v.asIdeal) (B ⧸ w.asIdeal) := by
      rw [hn, Ideal.inertiaDeg_algebraMap]
    haveI : FiniteDimensional (A ⧸ v.asIdeal) (B ⧸ w.asIdeal) :=
      FiniteDimensional.of_finrank_pos (hfr ▸ hpos)
    subst hfr
    set bas := Module.finBasis (A ⧸ v.asIdeal) (B ⧸ w.asIdeal) with hbas
    choose b hb using fun i => Ideal.Quotient.mk_surjective (I := w.asIdeal) (bas i)
    refine ⟨b, fun a ha i => ?_⟩
    have hquot : (∑ i, (Ideal.Quotient.mk v.asIdeal (a i)) • bas i) = 0 := by
      have : Ideal.Quotient.mk w.asIdeal (∑ i, algebraMap A B (a i) * b i) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 ha
      rw [map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hb i, Algebra.smul_def,
        Ideal.Quotient.algebraMap_mk_of_liesOver w.asIdeal v.asIdeal (a i)]
    have hzero := (Fintype.linearIndependent_iff.mp bas.linearIndependent)
      (fun i => Ideal.Quotient.mk v.asIdeal (a i)) hquot i
    exact (Ideal.Quotient.eq_zero_iff_mem).1 hzero

end VasiuICM.AdicLocalDegree
