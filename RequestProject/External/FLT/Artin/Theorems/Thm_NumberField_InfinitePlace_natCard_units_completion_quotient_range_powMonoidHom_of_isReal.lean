import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isReal

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isReal.lean` (source SHA-256 `650c4dd18f1d1529f9eaf8f3d431030aaff36ab95f9a9d97390a5303cd1887e6`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem NumberField.InfinitePlace.natCard_units_completion_quotient_range_powMonoidHom_of_isReal {K : Type*} [Field K]
    (w : NumberField.InfinitePlace K) (hw : w.IsReal) {n : ℕ} (hn : 0 < n) :
    Nat.card ((w.Completion)ˣ ⧸ (powMonoidHom n : (w.Completion)ˣ →* (w.Completion)ˣ).range)
      = if Even n then 2 else 1 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_InfinitePlace_natCard_units_completion_quotient_range_powMonoidHom_of_isReal.solution
