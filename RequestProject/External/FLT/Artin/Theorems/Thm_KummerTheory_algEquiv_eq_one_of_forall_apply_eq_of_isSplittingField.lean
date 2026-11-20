import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_KummerTheory_algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_KummerTheory_algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField.lean` (source SHA-256 `2be265a6a0b442279fa0726f4ae6e025932fde37b740ea61709019b3e80cc702`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem KummerTheory.algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField (K L : Type*) [Field K] [Field L]
    [Algebra K L] {n : ℕ} (S : Finset Kˣ)
    [Polynomial.IsSplittingField K L (∏ u ∈ S, (Polynomial.X ^ n - Polynomial.C ((u : Kˣ) : K)))]
    (σ : L ≃ₐ[K] L) (hσ : ∀ α : L, ∀ u ∈ S, α ^ n = algebraMap K L (u : K) → σ α = α) : σ = 1 := by p2m_exact_reverting @_root_.P2MW.S_KummerTheory_algEquiv_eq_one_of_forall_apply_eq_of_isSplittingField.solution
