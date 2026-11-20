import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.Artin.Theorems.Thm_HeckeCharacter_count_coe_fadContentHom
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_HeckeCharacter_raySymbolUnitsHom_fadContentHom.lean` (source SHA-256 `86fec2838c88bb2f755255b46a053f72f1c755408d4d026abdc2723389a9295b`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_HeckeCharacter_raySymbolUnitsHom_fadContentHom

set_option autoImplicit false
open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem solution
    (K : Type*) [Field K] [NumberField K] {M : Type*} [CommGroup M]
    (f : HeightOneSpectrum (𝓞 K) → M) (y : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    raySymbolUnitsHom K f (fadContentHom K y) = ∏ᶠ w : HeightOneSpectrum (𝓞 K), f w ^ placeOrd K y w := by
  show ∏ᶠ w : HeightOneSpectrum (𝓞 K), f w ^ FractionalIdeal.count K w
      ((fadContentHom K y : (FractionalIdeal ((𝓞 K)⁰) K)ˣ) : FractionalIdeal ((𝓞 K)⁰) K) = _
  exact finprod_congr fun w => by rw [HeckeCharacter.count_coe_fadContentHom]
