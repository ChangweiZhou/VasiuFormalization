import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NormIndex_AdmissibleExpOfDegree
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree.lean` (source SHA-256 `201e791403d538b3fc6f60c48de4da355a0f8c0b4ccc9515afdb3230a0c5db63`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree

set_option autoImplicit false

open NumberField NumberField.NormIndex

universe u v

theorem solution
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [Algebra K L]
    {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) {𝔣 : Ideal (𝓞 K)}
    (h : IsAdmissibleModulusOfDegree K L n 𝔣) : IsAdmissibleModulusOfDegree K L m 𝔣 := by
  refine ⟨h.1, fun v hv => (pow_dvd_pow _ ?_).trans (h.2 v hv)⟩
  have hm : m ≠ 0 := by
    rintro rfl
    exact hn (zero_dvd_iff.mp hmn)
  have hfac : ∀ p, m.factorization p ≤ n.factorization p := fun p =>
    (Nat.factorization_le_iff_dvd hm hn).mpr hmn p
  unfold admissibleExpOfDegree
  calc 1 + ∑ p ∈ m.primeFactors,
          (m.factorization p + 1) * Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) v.asIdeal
      ≤ 1 + ∑ p ∈ m.primeFactors,
          (n.factorization p + 1) * Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) v.asIdeal :=
        Nat.add_le_add_left
          (Finset.sum_le_sum fun p _ => Nat.mul_le_mul_right _ (Nat.succ_le_succ (hfac p))) 1
    _ ≤ 1 + ∑ p ∈ n.primeFactors,
          (n.factorization p + 1) * Ideal.ramificationIdx' (Ideal.span {(p : ℤ)}) v.asIdeal :=
        Nat.add_le_add_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hmn hn)
            fun _ _ _ => Nat.zero_le _) 1
