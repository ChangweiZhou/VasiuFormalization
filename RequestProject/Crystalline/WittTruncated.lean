import Mathlib
import RequestProject.Crystalline.WittBase

/-!
# Truncated Witt vectors `W_n(k)` and their divided powers

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 5.2.1 forms `\tilde R_e` as "the projective limit of artinian rings
  `S_e/I_n`", i.e. as an inverse limit of *nilpotent* thickenings; Va3 5.3.x
  (see the paragraph containing "As `Spec(\tilde R_e)` is a projective limit of
  nilpotent thickenings") uses exactly this presentation.  The corresponding
  arithmetic tower over `k` is the tower of truncated Witt vectors
  `W_n(k)` with its transition maps `W_{n+1}(k) → W_n(k)`, whose inverse limit
  is `W(k)`.
* Va3 5.4.1 works with `W(k)`; the crystalline evaluations of loc. cit. are
  computed on the PD thickenings `W_n(k) ↠ k`, whose ideals `p W_n(k)` are
  nilpotent.

Content of this file (all for `k` a perfect field of characteristic `p`):

* `Va3.WittTruncated.transition` — the transition maps of Mathlib's
  `TruncatedWittVector`, with their compatibilities (`transition_comp_truncate`,
  `transition_comp`);
* `ker_wittTruncate` — `ker(W(k) → W_n(k)) = p^n W(k)`, i.e. truncation *is*
  reduction modulo `p^n`;
* `truncatedResidue` — the reduction `W_n(k) ↠ k` and `ker` computation;
* `p_pow_eq_zero` and `span_p_pow_eq_bot` — the ideal `p W_n(k)` is nilpotent;
* `truncatedWittDividedPowers` — the canonical divided power structure on
  `p W_n(k)`, obtained from `W(k)` by Mathlib's quotient construction, together
  with the fact that all transition maps are PD morphisms.
-/

namespace Va3
namespace WittTruncated

open WittVector DividedPowers

variable (p : ℕ) [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

section CommRing

variable (k : Type*) [CommRing k]

/-- **`W_n(k)`, the ring of truncated Witt vectors of length `n`.**  This is
Mathlib's `TruncatedWittVector p n k`; we consume it rather than rewrap it. -/
abbrev W (n : ℕ) := TruncatedWittVector p n k

/-- **The truncation `W(k) ↠ W_n(k)`** (Mathlib's `WittVector.truncate`). -/
noncomputable def wittTruncate (n : ℕ) : 𝕎 k →+* W p k n := WittVector.truncate n

@[simp] lemma wittTruncate_eq (n : ℕ) :
    wittTruncate p k n = WittVector.truncate (p := p) (R := k) n := rfl

lemma wittTruncate_surjective (n : ℕ) : Function.Surjective (wittTruncate p k n) :=
  WittVector.truncate_surjective p n k

/-- **The transition map `W_{m}(k) → W_{n}(k)` for `n ≤ m`** (Mathlib's
`TruncatedWittVector.truncate`).  For `m = n+1` this is the transition map
`W_{n+1}(k) → W_n(k)` of the tower. -/
noncomputable def transition {n m : ℕ} (h : n ≤ m) : W p k m →+* W p k n :=
  TruncatedWittVector.truncate h

/-- The transitions are compatible with the truncations from `W(k)`:
`W(k) → W_m(k) → W_n(k)` equals `W(k) → W_n(k)`. -/
theorem transition_comp_wittTruncate {n m : ℕ} (h : n ≤ m) :
    (transition p k h).comp (wittTruncate p k m) = wittTruncate p k n :=
  TruncatedWittVector.truncate_comp_wittVector_truncate h

@[simp] theorem transition_wittTruncate {n m : ℕ} (h : n ≤ m) (x : 𝕎 k) :
    transition p k h (wittTruncate p k m x) = wittTruncate p k n x :=
  TruncatedWittVector.truncate_wittVector_truncate h x

/-- The tower of transition maps is compatible with composition. -/
theorem transition_comp {n₁ n₂ n₃ : ℕ} (h1 : n₁ ≤ n₂) (h2 : n₂ ≤ n₃) :
    (transition p k h1).comp (transition p k h2) = transition p k (h1.trans h2) :=
  TruncatedWittVector.truncate_comp h1 h2

theorem transition_surjective {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (transition p k h) :=
  TruncatedWittVector.truncate_surjective h

/-- **`W(k)` is the inverse limit of the `W_n(k)`** (injectivity half): an
element of `W(k)` is determined by its truncations. -/
theorem iInf_ker_wittTruncate :
    ⨅ n : ℕ, RingHom.ker (wittTruncate p k n) = ⊥ :=
  TruncatedWittVector.iInf_ker_truncate

end CommRing

section Perfect

variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- **Truncation is reduction modulo `p^n`:** the kernel of `W(k) → W_n(k)` is
the ideal `p^n W(k)`.  (Both sides are described by the vanishing of the first
`n` Witt coordinates.) -/
theorem ker_wittTruncate (n : ℕ) :
    RingHom.ker (wittTruncate p k n) = Ideal.span {(p : 𝕎 k) ^ n} := by
  ext x
  rw [wittTruncate_eq, WittVector.mem_ker_truncate,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

omit [CharP k p] [PerfectRing k p] in
/-- The image of `p W(k)` in `W_n(k)` is `p W_n(k)`. -/
theorem map_span_p (n : ℕ) :
    (Ideal.span {(p : 𝕎 k)}).map (wittTruncate p k n) =
      Ideal.span {(p : W p k n)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- `p^n = 0` in `W_n(k)`. -/
theorem p_pow_eq_zero (n : ℕ) : (p : W p k n) ^ n = 0 := by
  have h : wittTruncate p k n ((p : 𝕎 k) ^ n) = 0 := by
    rw [← RingHom.mem_ker, ker_wittTruncate]
    exact Ideal.mem_span_singleton_self _
  rwa [map_pow, map_natCast] at h

/-- **The ideal `p W_n(k)` is nilpotent**: its `n`-th power vanishes.  This is
the nilpotence required of the ideal of a crystalline PD thickening. -/
theorem span_p_pow_eq_bot (n : ℕ) :
    (Ideal.span {(p : W p k n)}) ^ n = ⊥ := by
  rw [Ideal.span_singleton_pow, p_pow_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]

end Perfect

section Field

variable (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

omit [CharP k p] [PerfectRing k p] in
/-- The elements of `ker(W(k) → W_n(k))` are killed by the reduction
`W(k) → k`, provided `n ≥ 1`. -/
theorem ker_wittTruncate_le_ker_residue {n : ℕ} (hn : 0 < n) :
    RingHom.ker (wittTruncate p k n) ≤ RingHom.ker (WittBase.residue p k) := by
  intro x hx
  rw [wittTruncate_eq, WittVector.mem_ker_truncate] at hx
  simpa [RingHom.mem_ker] using! hx 0 hn

/-- **The reduction `W_n(k) ↠ k`** (for `n ≥ 1`), obtained from the reduction
`W(k) ↠ k` of Va3 5.4.1 by the universal property of the surjection
`W(k) ↠ W_n(k)`. -/
noncomputable def truncatedResidue {n : ℕ} (hn : 0 < n) : W p k n →+* k :=
  RingHom.liftOfRightInverse (wittTruncate p k n) TruncatedWittVector.out
    (fun x => TruncatedWittVector.truncateFun_out x)
    ⟨WittBase.residue p k, ker_wittTruncate_le_ker_residue p k hn⟩

omit [CharP k p] [PerfectRing k p] in
/-- The reduction `W_n(k) → k` is compatible with the reduction `W(k) → k`. -/
@[simp] theorem truncatedResidue_wittTruncate {n : ℕ} (hn : 0 < n) (x : 𝕎 k) :
    truncatedResidue p k hn (wittTruncate p k n x) = WittBase.residue p k x := by
  have := RingHom.liftOfRightInverse_comp_apply (wittTruncate p k n) TruncatedWittVector.out
    (fun x => TruncatedWittVector.truncateFun_out x)
    ⟨WittBase.residue p k, ker_wittTruncate_le_ker_residue p k hn⟩ x
  exact this

omit [CharP k p] [PerfectRing k p] in
theorem truncatedResidue_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (truncatedResidue p k hn) := by
  intro a
  obtain ⟨x, hx⟩ := WittBase.residue_surjective p k a
  exact ⟨wittTruncate p k n x, by rw [truncatedResidue_wittTruncate, hx]⟩

/-- **The kernel of `W_n(k) ↠ k` is `p W_n(k)`.**  This is the PD ideal of the
thickening `W_n(k) ↠ k`. -/
theorem ker_truncatedResidue {n : ℕ} (hn : 0 < n) :
    RingHom.ker (truncatedResidue p k hn) = Ideal.span {(p : W p k n)} := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, rfl⟩ := wittTruncate_surjective p k n y
    rw [RingHom.mem_ker, truncatedResidue_wittTruncate] at hy
    have hx : x ∈ Ideal.span {(p : 𝕎 k)} := by
      rw [← WittBase.ker_residue p k]; exact hy
    rw [← map_span_p p k n]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    have : (p : W p k n) = wittTruncate p k n (p : 𝕎 k) := (map_natCast _ p).symm
    rw [this, truncatedResidue_wittTruncate]
    simp [WittBase.residue]

/-- Every ideal contained in `p W(k)` is a sub-PD-ideal for the canonical
divided powers of `p W(k)`; in particular this applies to
`ker(W(k) → W_n(k)) ⊓ p W(k)`. -/
theorem isSubDPIdeal_ker_inf (n : ℕ) :
    (WittBase.wittDividedPowers p k).IsSubDPIdeal
      (RingHom.ker (wittTruncate p k n) ⊓ Ideal.span {(p : 𝕎 k)}) where
  isSubideal := inf_le_right
  dpow_mem m hm x hx := by
    have hspan := WittBase.wittDividedPowers_dpow_mem_span_self p k hm hx.2
    have hle : Ideal.span {x} ≤
        RingHom.ker (wittTruncate p k n) ⊓ Ideal.span {(p : 𝕎 k)} := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hx
    exact hle hspan

/-- **The canonical divided power structure on `p W_n(k)`.**

It is obtained from the divided powers of `p W(k)` (Va3 5.2.1, 5.4.1) by
Mathlib's quotient construction; concretely `γ_m(p a) = (p^m/m!) a^m` computed
in `W(k)` and then truncated.  There is *no restriction on `p`* and no
restriction on `n`: the denominators are absorbed because `v_p(m!) ≤ m - 1`. -/
noncomputable def truncatedWittDividedPowers (n : ℕ) :
    DividedPowers (Ideal.span {(p : W p k n)}) :=
  DividedPowers.Quotient.OfSurjective.dividedPowers (WittBase.wittDividedPowers p k)
    (wittTruncate_surjective p k n) (map_span_p p k n).symm (isSubDPIdeal_ker_inf p k n)

/-- The truncation `W(k) → W_n(k)` is a divided power morphism. -/
theorem isDPMorphism_wittTruncate (n : ℕ) :
    IsDPMorphism (WittBase.wittDividedPowers p k) (truncatedWittDividedPowers p k n)
      (wittTruncate p k n) :=
  DividedPowers.Quotient.OfSurjective.isDPMorphism _ _ _ _

/-- The divided powers of `p W_n(k)` are computed from those of `p W(k)`. -/
theorem truncatedWittDividedPowers_dpow (n m : ℕ) {x : 𝕎 k}
    (hx : x ∈ Ideal.span {(p : 𝕎 k)}) :
    (truncatedWittDividedPowers p k n).dpow m (wittTruncate p k n x) =
      wittTruncate p k n ((WittBase.wittDividedPowers p k).dpow m x) :=
  DividedPowers.Quotient.OfSurjective.dpow_apply _ _ _ _ hx

/-- **The transition maps of the tower are PD morphisms**, i.e. the divided
power structures on `p W_{m}(k)` and `p W_{n}(k)` are compatible with
truncation.  This is the compatibility required by the crystal axioms. -/
theorem isDPMorphism_transition {n m : ℕ} (h : n ≤ m) :
    IsDPMorphism (truncatedWittDividedPowers p k m) (truncatedWittDividedPowers p k n)
      (transition p k h) := by
  constructor
  · rw [← map_span_p p k m, Ideal.map_map, transition_comp_wittTruncate, map_span_p]
  · intro j y hy
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (wittTruncate_surjective p k m)).1
        (by rw [map_span_p]; exact hy)
    rw [truncatedWittDividedPowers_dpow p k m j hx, transition_wittTruncate,
      transition_wittTruncate, truncatedWittDividedPowers_dpow p k n j hx]

end Field

end WittTruncated
end Va3
