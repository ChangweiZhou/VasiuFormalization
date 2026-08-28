import RequestProject.Verified.FamilyIdealIdempotentDistributivity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Dedekind chart bases satisfy the distributivity law of `n`-fold patching

`n`-fold Milnor patching over a closed cover `⨅ i, I i = ⊥` needs the
distributivity law

```
(⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)
```

and `RequestProject/Concrete/FamilyPatchingObstruction.lean` shows that the
hypothesis cannot be dropped.  The criteria available so far were: two charts,
pairwise comaximal charts, charts cut out by idempotents, chains, and — the
general engine — any base whose ideal lattice is distributive
(`FamilyIdealQuotientEqualizer.distributive_of_sup_inf_le`).

This file adds a criterion that is stated purely in terms of the base ring and
covers arbitrary chart families over the classical arithmetic bases:

* `Ideal.sup_inf_le_of_isDedekindDomain` — **the ideal lattice of a Dedekind
  domain is distributive**.  The proof multiplies the inequality by
  `M = J ⊔ K ⊔ L`, where `Ideal.sup_mul_inf` turns both sides into products of
  the ideals involved, and then cancels `M` using that ideals of a Dedekind
  domain form a cancellative monoid with zero under multiplication;
* `FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain` — hence
  *every* finite family of chart ideals over a Dedekind domain satisfies the
  distributivity law of `n`-fold patching.

In particular the law is automatic over `ℤ`, over any PID, and over the ring
of integers of a number field, with no comaximality, idempotency or chain
condition on the charts.
-/

set_option maxHeartbeats 1000000

namespace VasiuICM

universe u v

namespace Ideal

/-- **The ideal lattice of a Dedekind domain is distributive.**

Only the `≤` half needs proof; the reverse inequality holds in every lattice. -/
theorem sup_inf_le_of_isDedekindDomain {A : Type u} [CommRing A] [IsDedekindDomain A]
    (J K L : Ideal A) : (J ⊔ L) ⊓ (K ⊔ L) ≤ (J ⊓ K) ⊔ L := by
  classical
  by_cases hM : (J ⊔ K ⊔ L) = 0
  · have hJ : J = 0 := le_bot_iff.mp (le_trans (le_sup_left.trans le_sup_left) hM.le)
    have hK : K = 0 := le_bot_iff.mp (le_trans (le_sup_right.trans le_sup_left) hM.le)
    have hL : L = 0 := le_bot_iff.mp (le_trans le_sup_right hM.le)
    simp [hJ, hK, hL]
  · set M : Ideal A := J ⊔ K ⊔ L with hMdef
    set Y : Ideal A := (J ⊓ K) ⊔ L with hYdef
    have hJM : J ≤ M := le_sup_left.trans le_sup_left
    have hKM : K ≤ M := le_sup_right.trans le_sup_left
    have hLM : L ≤ M := le_sup_right
    have hLY : L ≤ Y := le_sup_right
    have hIY : J ⊓ K ≤ Y := le_sup_left
    have key : ((J ⊔ L) ⊓ (K ⊔ L)) * M ≤ Y * M := by
      have hsup : (J ⊔ L) ⊔ (K ⊔ L) = M := by rw [hMdef]; ac_rfl
      have h1 : ((J ⊔ L) ⊓ (K ⊔ L)) * M = (J ⊔ L) * (K ⊔ L) := by
        rw [← hsup, mul_comm]
        exact _root_.Ideal.sup_mul_inf _ _
      rw [h1, _root_.Ideal.sup_mul, _root_.Ideal.mul_sup, _root_.Ideal.mul_sup]
      have h2 : (J ⊓ K) * J ⊔ (J ⊓ K) * K = J * K := by
        rw [← _root_.Ideal.mul_sup, mul_comm (J ⊓ K) (J ⊔ K)]
        exact _root_.Ideal.sup_mul_inf J K
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · rw [← h2]
        exact sup_le (_root_.Ideal.mul_mono hIY hJM) (_root_.Ideal.mul_mono hIY hKM)
      · calc J * L = L * J := mul_comm _ _
          _ ≤ Y * M := _root_.Ideal.mul_mono hLY hJM
      · exact _root_.Ideal.mul_mono hLY hKM
      · exact _root_.Ideal.mul_mono hLY hLM
    have hdvd : Y * M ∣ ((J ⊔ L) ⊓ (K ⊔ L)) * M := _root_.Ideal.dvd_iff_le.mpr key
    rw [mul_dvd_mul_iff_right hM] at hdvd
    exact _root_.Ideal.dvd_iff_le.mp hdvd

end Ideal

namespace FamilyIdealQuotientEqualizer

variable {A : Type u} [CommRing A] [IsDedekindDomain A] {ι : Type v} (I : ι → Ideal A)

/-- **Every family of charts over a Dedekind domain satisfies the
distributivity law of `n`-fold patching.**  No comaximality, idempotency or
chain condition on the charts is needed: the ideal lattice of the base is
already distributive. -/
theorem distributive_of_isDedekindDomain (a : ι) (s : Finset ι) :
    (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a) :=
  distributive_of_sup_inf_le I
    (fun J K L => Ideal.sup_inf_le_of_isDedekindDomain J K L) a s

end FamilyIdealQuotientEqualizer

end VasiuICM
