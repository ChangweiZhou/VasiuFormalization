import Mathlib
import RequestProject.Crystalline.PDThickening

/-!
# Examples of PD thickenings

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* The trivial thickening `Spec(Λ/I) = Spec(Λ/I)` is the initial test object of
  any crystalline site; it is the degenerate case of the thickening of
  Va3 5.2.2.
* The thickenings `W_n(k) ↠ k` are the arithmetic test objects over which the
  crystalline cohomology of Va3 5.4.1 e) is evaluated; their tower, with the
  transition maps `W_{n+1}(k) → W_n(k)`, is the arithmetic incarnation of the
  "projective limit of nilpotent thickenings" of Va3 5.3.x.

Both examples are actual objects of the category `Va3.Crystalline.PDThickening`
constructed in `PDThickening.lean`, and the transition maps are actual
morphisms of that category.
-/

universe u

namespace Va3
namespace Crystalline

open DividedPowers CategoryTheory

section Trivial

variable {Λ : Type u} [CommRing Λ] {I : Ideal Λ} (γ : DividedPowers I)

/-- **The trivial PD thickening** `Λ/I = Λ/I` with zero ideal and the (unique)
divided powers of the zero ideal.  It is an actual object of the crystalline
test category over `(Λ, I, γ)`. -/
noncomputable def trivialThickening : PDThickening Λ I γ where
  T := Λ ⧸ I
  U := Λ ⧸ I
  proj := RingHom.id _
  proj_surjective := Function.surjective_id
  J := ⊥
  J_eq_ker := by
    ext x
    simp [RingHom.mem_ker]
  dp := dividedPowersBot _
  nilpotent := ⟨1, by simp⟩
  compat := by
    classical
    constructor
    · rw [show (algebraMap Λ (Λ ⧸ I)) = Ideal.Quotient.mk I from rfl,
        Ideal.map_quotient_self]
    · intro n a ha
      have h0 : (algebraMap Λ (Λ ⧸ I)) a = 0 := by
        rw [show (algebraMap Λ (Λ ⧸ I)) = Ideal.Quotient.mk I from rfl,
          Ideal.Quotient.eq_zero_iff_mem]
        exact ha
      rw [h0, dividedPowersBot_dpow_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [if_pos ⟨rfl, rfl⟩, γ.dpow_zero ha, map_one]
      · rw [if_neg (by simp [hn])]
        exact ((Ideal.Quotient.eq_zero_iff_mem).2 (γ.dpow_mem hn ha)).symm

end Trivial

section Witt

open WittTruncated

variable (p : ℕ) [hp : Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- `W_n(k)` is an algebra over `W(k)` via the truncation map. -/
noncomputable instance algebraWittTruncated (n : ℕ) : Algebra (𝕎 k) (W p k n) :=
  (wittTruncate p k n).toAlgebra

omit [CharP k p] [PerfectRing k p] in
lemma algebraMap_wittTruncated (n : ℕ) :
    algebraMap (𝕎 k) (W p k n) = wittTruncate p k n := rfl

/-- **The PD thickening `W_n(k) ↠ k`** (`n ≥ 1`) over the base PD ring
`(W(k), pW(k), γ)`.

All the data are actual: the surjection is the reduction `W_n(k) ↠ k`, its
kernel is `p W_n(k)`, this ideal is nilpotent (`(pW_n(k))^n = 0`), it carries
the canonical divided powers coming from `W(k)`, and the structural map
`W(k) → W_n(k)` is a divided power morphism.  These are the test objects over
which Va3 5.4.1 e) evaluates crystalline cohomology. -/
noncomputable def wittThickening {n : ℕ} (hn : 0 < n) :
    PDThickening (𝕎 k) (Ideal.span {(p : 𝕎 k)}) (WittBase.wittDividedPowers p k) where
  T := W p k n
  U := k
  proj := truncatedResidue p k hn
  proj_surjective := truncatedResidue_surjective p k hn
  J := Ideal.span {(p : W p k n)}
  J_eq_ker := (ker_truncatedResidue p k hn).symm
  dp := truncatedWittDividedPowers p k n
  nilpotent := ⟨n, span_p_pow_eq_bot p k n⟩
  compat := isDPMorphism_wittTruncate p k n

/-- **The transition maps of the Witt tower are morphisms of PD thickenings.**

For `1 ≤ n ≤ m` the truncation `W_m(k) → W_n(k)` together with the identity of
`k` is an actual morphism `wittThickening m ⟶ wittThickening n` in the
crystalline test category: it is a commuting square over `W(k)` respecting the
divided power operations. -/
noncomputable def wittTransitionHom {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ≤ m) :
    wittThickening p k hm ⟶ wittThickening p k hn where
  mapT := transition p k h
  mapU := RingHom.id k
  base_comp := by
    simpa [algebraMap_wittTruncated] using! transition_comp_wittTruncate p k h
  square := by
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := wittTruncate_surjective p k m y
    show truncatedResidue p k hn (transition p k h (wittTruncate p k m x)) =
      RingHom.id k (truncatedResidue p k hm (wittTruncate p k m x))
    rw [transition_wittTruncate, truncatedResidue_wittTruncate, RingHom.id_apply,
      truncatedResidue_wittTruncate]
  isDP := isDPMorphism_transition p k h

/-- Compatibility of the tower: the transition morphisms compose correctly
(§8: composition, reduction mod `p^n`, compatibility with Witt truncation). -/
theorem wittTransitionHom_comp {n₁ n₂ n₃ : ℕ} (h1 : 0 < n₁) (h2 : 0 < n₂) (h3 : 0 < n₃)
    (h12 : n₁ ≤ n₂) (h23 : n₂ ≤ n₃) :
    wittTransitionHom p k h2 h3 h23 ≫ wittTransitionHom p k h1 h2 h12 =
      wittTransitionHom p k h1 h3 (h12.trans h23) := by
  apply PDThickening.Hom.ext
  · exact transition_comp p k h12 h23
  · rfl

/-- The transition morphism for `n = m` is the identity. -/
theorem wittTransitionHom_self {n : ℕ} (hn : 0 < n) :
    wittTransitionHom p k hn hn le_rfl = CategoryTheory.CategoryStruct.id _ := by
  apply PDThickening.Hom.ext
  · apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := wittTruncate_surjective p k n y
    show transition p k le_rfl (wittTruncate p k n x) = RingHom.id _ (wittTruncate p k n x)
    rw [transition_wittTruncate, RingHom.id_apply]
  · rfl

end Witt

end Crystalline
end Va3

namespace Va3
namespace Crystalline

section NonVacuity

open WittTruncated

/-- **Non-vacuity.**  For the concrete perfect field `k = 𝔽_p` the crystalline
test category over `(W(𝔽_p), pW(𝔽_p), γ)` really has objects: the thickenings
`W_n(𝔽_p) ↠ 𝔽_p`.  (Va3 5.4.1 uses `k` algebraically closed; any perfect field
works for the constructions of this round.) -/
noncomputable example (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    PDThickening (WittVector p (ZMod p)) (Ideal.span {(p : WittVector p (ZMod p))})
      (WittBase.wittDividedPowers p (ZMod p)) :=
  wittThickening p (ZMod p) hn

/-- Non-vacuity of the whole crystalline test category over `W(𝔽_p)`. -/
theorem nonempty_pDThickening (p : ℕ) [Fact p.Prime] :
    Nonempty (PDThickening (WittVector p (ZMod p)) (Ideal.span {(p : WittVector p (ZMod p))})
      (WittBase.wittDividedPowers p (ZMod p))) :=
  ⟨wittThickening p (ZMod p) Nat.one_pos⟩

end NonVacuity

end Crystalline
end Va3
