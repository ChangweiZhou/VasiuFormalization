import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.Artin.Theorems.Thm_HeckeCharacter_count_coe_fadContentHom
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_HeckeCharacter_fadContentHom_mem_coprimeToModulus_iff.lean` (source SHA-256 `aaa87c10c7eb4fc2be6ce1d66c7afaed56a2fce33b6b1abe61c9f7d3ace8c692`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_HeckeCharacter_fadContentHom_mem_coprimeToModulus_iff

set_option autoImplicit false
open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem solution
    (K : Type*) [Field K] [NumberField K] {𝔣 : Ideal (𝓞 K)} (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    fadContentHom K y ∈ coprimeToModulus K 𝔣 ↔
      ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ 𝔣 → placeOrd K y w = 0 := by
  simp only [mem_coprimeToModulus_iff, HeckeCharacter.count_coe_fadContentHom]
