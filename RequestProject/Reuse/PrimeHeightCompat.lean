import Mathlib.RingTheory.Ideal.Height

/-!
# Compatibility: `Ideal.primeHeight`

Mathlib v4.31.0 made `Ideal.primeHeight` and `Ideal.height_eq_primeHeight` private and states its
lemmas with `Ideal.height` instead. This file restores the v4.28.0 public names with the same
definition (`Order.height` of the point of the prime spectrum) and the same statements, proved from
Mathlib's current API, so that the repository's statements keep their meaning. Statements and
definitions follow Mathlib v4.28.0, `Mathlib/RingTheory/Ideal/Height.lean` (Apache 2.0; authors
Wanyi He, Jiedong Jiang, Jingting Wang, Andrew Yang, Shouxin Zhang).
-/

variable {R : Type*} [CommRing R]

/-- The height of a prime ideal: `Order.height` of the corresponding point of the prime spectrum
(the Mathlib v4.28.0 definition). -/
noncomputable def Ideal.primeHeight (I : Ideal R) [hI : I.IsPrime] : ℕ∞ :=
  Order.height (⟨I, hI⟩ : PrimeSpectrum R)

lemma Ideal.height_eq_primeHeight (I : Ideal R) [I.IsPrime] : I.height = I.primeHeight :=
  PrimeSpectrum.height_eq_orderHeight ⟨I, inferInstance⟩

lemma Ideal.primeHeight_ne_top (I : Ideal R) [I.FiniteHeight] [I.IsPrime] :
    I.primeHeight ≠ ⊤ := by
  rw [← I.height_eq_primeHeight]
  exact Ideal.height_ne_top ‹I.IsPrime›.ne_top

lemma Ideal.primeHeight_lt_top (I : Ideal R) [I.FiniteHeight] [I.IsPrime] :
    I.primeHeight < ⊤ := by
  rw [← I.height_eq_primeHeight]
  exact Ideal.height_lt_top ‹I.IsPrime›.ne_top

@[gcongr]
lemma Ideal.primeHeight_mono {I J : Ideal R} [I.IsPrime] [J.IsPrime] (h : I ≤ J) :
    I.primeHeight ≤ J.primeHeight := by
  unfold primeHeight
  exact Order.height_mono h

lemma Ideal.primeHeight_add_one_le_of_lt {I J : Ideal R} [I.IsPrime] [J.IsPrime] (h : I < J) :
    I.primeHeight + 1 ≤ J.primeHeight := by
  unfold primeHeight
  exact Order.height_add_one_le h

@[gcongr]
lemma Ideal.primeHeight_strict_mono {I J : Ideal R} [I.IsPrime] [J.IsPrime]
    (h : I < J) [J.FiniteHeight] :
    I.primeHeight < J.primeHeight := by
  have : I.FiniteHeight := by
    rw [Ideal.finiteHeight_iff, ← lt_top_iff_ne_top, Ideal.height_eq_primeHeight]
    right
    exact lt_of_le_of_lt (Ideal.primeHeight_mono h.le) (Ideal.primeHeight_lt_top J)
  rw [primeHeight]
  exact Order.height_strictMono h (Ideal.primeHeight_lt_top _)

lemma Ideal.primeHeight_le_ringKrullDim {I : Ideal R} [I.IsPrime] :
    I.primeHeight ≤ ringKrullDim R := Order.height_le_krullDim _

lemma Ideal.primeHeight_eq_zero_iff {I : Ideal R} [I.IsPrime] :
    I.primeHeight = 0 ↔ I ∈ minimalPrimes R := by
  rw [← Ideal.height_eq_primeHeight]
  exact Ideal.height_eq_zero_iff
