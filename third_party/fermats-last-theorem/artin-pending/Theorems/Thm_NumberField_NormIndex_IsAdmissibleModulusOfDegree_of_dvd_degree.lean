import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_NormIndex_AdmissibleExpOfDegree
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree.lean` (source SHA-256 `c7c2cac8e6c440f4b399dbc30a482a805978f896441191a2ecf377677e77256b`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField NumberField.NormIndex

universe u v

theorem NumberField.NormIndex.IsAdmissibleModulusOfDegree.of_dvd_degree
    (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [Algebra K L]
    {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) {𝔣 : Ideal (𝓞 K)}
    (h : IsAdmissibleModulusOfDegree K L n 𝔣) : IsAdmissibleModulusOfDegree K L m 𝔣 := by p2m_exact_reverting @_root_.P2MW.S_NumberField_NormIndex_IsAdmissibleModulusOfDegree_of_dvd_degree.solution
