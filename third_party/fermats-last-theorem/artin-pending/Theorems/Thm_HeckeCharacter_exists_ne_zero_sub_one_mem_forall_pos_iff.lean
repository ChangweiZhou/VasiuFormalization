import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_exists_ne_zero_sub_one_mem_forall_pos_iff

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_exists_ne_zero_sub_one_mem_forall_pos_iff.lean` (source SHA-256 `2197f74716430e17cc3fe0220efa63edf526f690c077e208f474742dc6c75892`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors

theorem HeckeCharacter.exists_ne_zero_sub_one_mem_forall_pos_iff
    (K : Type*) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (ε : (K →+* ℝ) → Prop) :
    ∃ β : 𝓞 K, β ≠ 0 ∧ β - 1 ∈ 𝔣 ∧ ∀ τ : K →+* ℝ, (0 < τ (β : K) ↔ ε τ) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_exists_ne_zero_sub_one_mem_forall_pos_iff.solution
