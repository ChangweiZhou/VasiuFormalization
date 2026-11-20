import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_Deep_NTSupply_count_coe_finprod_primeUnit_zpow.lean` (source SHA-256 `546dbe9c88a718a113d858b4cbbbafc7d902267a52997e720f5d1354cc7e93b9`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_Deep_NTSupply_count_coe_finprod_primeUnit_zpow

set_option autoImplicit false
open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem solution
    (K : Type*) [Field K] [NumberField K]
    (n : HeightOneSpectrum (𝓞 K) → ℤ) (hn : (Function.support n).Finite) (w : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K w
      (((∏ᶠ v : HeightOneSpectrum (𝓞 K), primeUnit K v ^ n v : (FractionalIdeal ((𝓞 K)⁰) K)ˣ)) :
        FractionalIdeal ((𝓞 K)⁰) K) = n w := by
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) => primeUnit K v ^ n v).Finite := by
    refine hn.subset fun v hv => ?_
    rw [Function.mem_support]
    intro h
    exact hv (by simp [h])
  have hmap := MonoidHom.map_finprod (Units.coeHom (FractionalIdeal ((𝓞 K)⁰) K)) hsupp
  simp only [Units.coeHom_apply] at hmap
  rw [hmap]
  simp_rw [Units.val_zpow_eq_zpow_val, primeUnit_val]
  apply FractionalIdeal.count_finprod K w n
  rw [Filter.eventually_cofinite]
  exact hn
