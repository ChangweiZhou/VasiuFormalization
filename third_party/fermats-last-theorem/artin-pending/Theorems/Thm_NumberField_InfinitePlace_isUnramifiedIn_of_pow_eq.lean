import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_InfinitePlace_isUnramifiedIn_of_pow_eq

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_InfinitePlace_isUnramifiedIn_of_pow_eq.lean` (source SHA-256 `6ba730492f7e1163bbaceff62d86a87635b7a4c3ab66c2abcfa84f23868618ef`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem NumberField.InfinitePlace.isUnramifiedIn_of_pow_eq
    (E M : Type*) [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M]
    {p : ℕ} (hp : p.Prime) (hζ : (primitiveRoots p E).Nonempty) (u : E) (α : M) (hα : α ^ p = algebraMap E M u)
    (hgen : IntermediateField.adjoin E {α} = ⊤)
    (w : NumberField.InfinitePlace E)
    (hb : w.IsReal → ∃ b : w.Completion, algebraMap E w.Completion u = b ^ p) :
    w.IsUnramifiedIn M := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlace_isUnramifiedIn_of_pow_eq.solution
