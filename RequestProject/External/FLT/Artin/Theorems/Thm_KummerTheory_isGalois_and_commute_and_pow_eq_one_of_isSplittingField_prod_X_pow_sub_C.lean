import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_KummerTheory_isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_KummerTheory_isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C.lean` (source SHA-256 `f4f84732bf2eddc5b646ffeb706c9ab1f0cf6b9af53bf46a1c922f440049f3d2`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem KummerTheory.isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C
    (K L : Type*) [Field K] [Field L] [Algebra K L] {n : ℕ} (hμ : (primitiveRoots n K).Nonempty)
    (S : Finset Kˣ) [Polynomial.IsSplittingField K L (∏ u ∈ S, (Polynomial.X ^ n - Polynomial.C ((u : Kˣ) : K)))] :
    IsGalois K L ∧ (∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧ ∀ σ : L ≃ₐ[K] L, σ ^ n = 1 := by p2m_exact_reverting @_root_.P2MW.S_KummerTheory_isGalois_and_commute_and_pow_eq_one_of_isSplittingField_prod_X_pow_sub_C.solution
