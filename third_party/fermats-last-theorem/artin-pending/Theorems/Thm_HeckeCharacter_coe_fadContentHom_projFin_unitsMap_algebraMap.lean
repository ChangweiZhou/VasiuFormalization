import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap.lean` (source SHA-256 `68848454e8f7c8805cb9e121c9bcf5a6bcc992b14a9dee396442d5925bb32265`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem HeckeCharacter.coe_fadContentHom_projFin_unitsMap_algebraMap
    (K : Type*) [Field K] [NumberField K] (α : Kˣ) :
    ((fadContentHom K (projFin K (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K) α)) :
        (FractionalIdeal ((𝓞 K)⁰) K)ˣ) : FractionalIdeal ((𝓞 K)⁰) K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (α : K) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_coe_fadContentHom_projFin_unitsMap_algebraMap.solution
