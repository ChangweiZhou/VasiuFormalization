import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aLocalCFT_decompositionSubgroup_exists_integralNormalBasis

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aLocalCFT_decompositionSubgroup_exists_integralNormalBasis.lean` (source SHA-256 `271585d14bb9a6b3feedeec3409e4562befa30547c698c5ece359bba38ee8964`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

theorem M4aLocalCFT.decompositionSubgroup_exists_integralNormalBasis
    {K L : Type*} [Field K] [Field L] [Algebra K L] (A : ValuationSubring L)
    [Finite (A.decompositionSubgroup K)] :
    letI := Fintype.ofFinite (A.decompositionSubgroup K)
    ∃ α : L, α ∈ A ∧
      LinearIndependent (FixedPoints.subfield (A.decompositionSubgroup K) L)
        (fun s : A.decompositionSubgroup K => s • α) ∧
      ∃ d : L, d ∈ A ∧ d ≠ 0 ∧ (∀ s : A.decompositionSubgroup K, s • d = d) ∧
        ∀ a : L, a ∈ A → ∃ c : A.decompositionSubgroup K → L,
          (∀ s, c s ∈ A) ∧ (∀ s t : A.decompositionSubgroup K, t • c s = c s) ∧
          d * a = ∑ s, c s * s • α := by p2m_exact_reverting @_root_.P2MW.S_M4aLocalCFT_decompositionSubgroup_exists_integralNormalBasis.solution
