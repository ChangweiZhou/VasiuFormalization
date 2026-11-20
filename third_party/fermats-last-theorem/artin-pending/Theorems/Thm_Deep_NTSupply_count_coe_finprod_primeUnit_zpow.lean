import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_Deep_NTSupply_count_coe_finprod_primeUnit_zpow

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_Deep_NTSupply_count_coe_finprod_primeUnit_zpow.lean` (source SHA-256 `a9a6c09b71eb94e3f210a285c3c945735986bc4974447a3992233d95de8dec29`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem Deep.NTSupply.count_coe_finprod_primeUnit_zpow
    (K : Type*) [Field K] [NumberField K]
    (n : HeightOneSpectrum (𝓞 K) → ℤ) (hn : (Function.support n).Finite) (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w
      (((∏ᶠ v : HeightOneSpectrum (𝓞 K), primeUnit K v ^ n v : (FractionalIdeal ((𝓞 K)⁰) K)ˣ)) :
        FractionalIdeal ((𝓞 K)⁰) K) = n w := by p2m_exact_reverting @_root_.P2MW.S_Deep_NTSupply_count_coe_finprod_primeUnit_zpow.solution
