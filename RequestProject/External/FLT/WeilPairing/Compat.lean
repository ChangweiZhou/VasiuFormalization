/-
Compatibility layer for the Weil-pairing closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

The donor is built against Mathlib v4.33; this project pins Mathlib v4.28.  This file supplies,
under the newer Mathlib names, the few declarations and notations the ported closure uses that
the pinned Mathlib does not have.  Each is defined or proved here from the pinned API and is
definitionally the pinned object (e.g. `W⁄K` is `(W.baseChange K).toAffine`).
-/
import Mathlib

set_option autoImplicit false

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- Newer-Mathlib name: the Weierstrass curve in affine coordinates base changed to an
`R`-algebra `S`.  Definitionally `(W.baseChange S).toAffine`. -/
abbrev baseChange (W : Affine R) (S : Type*) [CommRing S] [Algebra R S] : Affine S :=
  WeierstrassCurve.baseChange W S

/-- Newer-Mathlib notation `W⁄S` for `WeierstrassCurve.Affine.baseChange W S`. -/
scoped notation:max W:max "⁄" S:max => baseChange W S

end WeierstrassCurve.Affine

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

theorem valuation_eq_one_iff_notMem (v : HeightOneSpectrum R) {r : R} :
    v.valuation K (algebraMap R K r) = 1 ↔ r ∉ v.asIdeal := by
  rw [valuation_of_algebraMap]; exact intValuation_eq_one_iff

theorem exists_primeCompl_mul_eq_of_integer {v : HeightOneSpectrum R} (x : K)
    (hx : v.valuation K x ≤ 1) :
    ∃ (n : R) (d : v.asIdeal.primeCompl), x * algebraMap R K d = algebraMap R K n := by
  classical
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) x
  simp only at hab
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  set k : ℕ := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b} : Ideal R)).factors
  have hvb : v.intValuation b = exp (-(k : ℤ)) := by
    rw [intValuation_if_neg v hb0]
  have hbk : b ∈ v.asIdeal ^ k := (intValuation_le_pow_iff_mem v b k).1 hvb.le
  have hbk1 : b ∉ v.asIdeal ^ (k + 1) := by
    intro h
    have := (intValuation_le_pow_iff_mem v b (k + 1)).2 h
    rw [hvb, exp_le_exp] at this
    push_cast at this; omega
  -- valuation of `a`
  have hbK : algebraMap R K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hb0
  have hva : v.intValuation a ≤ exp (-(k : ℤ)) := by
    have : v.valuation K (algebraMap R K a) = v.valuation K x * v.valuation K (algebraMap R K b) := by
      rw [← hab, map_mul]
    rw [valuation_of_algebraMap, valuation_of_algebraMap, hvb] at this
    rw [this]
    exact mul_le_of_le_one_left zero_le' hx
  have hak : a ∈ v.asIdeal ^ k := (intValuation_le_pow_iff_mem v a k).1 hva
  -- factor `(b) = v^k * J`
  have hdvd : v.asIdeal ^ k ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hbk)
  obtain ⟨J, hJ⟩ := hdvd
  have hJv : ¬ J ≤ v.asIdeal := by
    intro hle
    apply hbk1
    have : Ideal.span {b} ≤ v.asIdeal ^ (k + 1) := by
      rw [hJ, pow_succ]; exact Ideal.mul_mono_right hle
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  obtain ⟨d, hdJ, hdv⟩ := Set.not_subset.1 hJv
  have hmem : a * d ∈ Ideal.span {b} := by
    rw [hJ]; exact Ideal.mul_mem_mul hak hdJ
  obtain ⟨n, hn⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨n, ⟨d, hdv⟩, ?_⟩
  apply mul_right_cancel₀ hbK
  simp only
  calc x * algebraMap R K d * algebraMap R K b = x * algebraMap R K b * algebraMap R K d := by ring
    _ = algebraMap R K (a * d) := by rw [hab, map_mul]
    _ = algebraMap R K n * algebraMap R K b := by rw [← hn, map_mul]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Newer-Mathlib definition: the pullback of a height-one prime along a surjective ring
homomorphism. -/
def comap (v : HeightOneSpectrum S) (f : R →+* S) (hf : Function.Surjective f) :
    HeightOneSpectrum R where
  asIdeal := v.asIdeal.comap f
  isPrime := Ideal.comap_isPrime f v.asIdeal
  ne_bot := by
    intro h
    apply v.ne_bot
    rw [eq_bot_iff]
    intro s hs
    obtain ⟨r, rfl⟩ := hf s
    have : r ∈ v.asIdeal.comap f := hs
    rw [h, Ideal.mem_bot] at this
    rw [this, map_zero]
    exact Ideal.zero_mem _

@[simp] theorem comap_asIdeal (v : HeightOneSpectrum S) (f : R →+* S)
    (hf : Function.Surjective f) : (v.comap f hf).asIdeal = v.asIdeal.comap f :=
  rfl

end IsDedekindDomain.HeightOneSpectrum

-- Newer Mathlib derives `DecidableEq` for affine points; the pinned Mathlib does not.
deriving instance DecidableEq for WeierstrassCurve.Affine.Point
