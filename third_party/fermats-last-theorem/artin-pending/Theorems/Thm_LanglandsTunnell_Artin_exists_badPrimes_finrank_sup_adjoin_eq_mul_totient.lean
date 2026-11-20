import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_LanglandsTunnell_Artin_exists_badPrimes_finrank_sup_adjoin_eq_mul_totient

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_LanglandsTunnell_Artin_exists_badPrimes_finrank_sup_adjoin_eq_mul_totient.lean` (source SHA-256 `e5711cb8aa3ed22490fcbdbed916e2e347c03fda33be967543c565cffd0a6522`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

universe u v

theorem LanglandsTunnell.Artin.exists_badPrimes_finrank_sup_adjoin_eq_mul_totient
    {K : Type u} [Field K] [NumberField K] {Ω : Type v} [Field Ω] [Algebra K Ω]
    (F : IntermediateField K Ω) [FiniteDimensional K F] :
    ∃ B₀ : Finset ℕ, (∀ p ∈ B₀, p.Prime) ∧
      ∀ (m : ℕ) [NeZero m] (ζ : Ω), IsPrimitiveRoot ζ m → (∀ p ∈ m.primeFactors, p ∉ B₀) →
        Module.finrank K ↥(F ⊔ IntermediateField.adjoin K {ζ}) = Module.finrank K F * m.totient := by p2m_exact_reverting @_root_.P2MW.S_LanglandsTunnell_Artin_exists_badPrimes_finrank_sup_adjoin_eq_mul_totient.solution
