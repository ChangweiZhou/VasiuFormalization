import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap.lean` (source SHA-256 `f2ec50ce9239db31d777cf6f325f4097a23600b68c0a18a234bd728243b52224`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors

theorem HeckeCharacter.fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (β : Lˣ) :
    fracRelNormUnit K L
        (fadContentHom L (projFin L (Units.map (algebraMap L (AdeleRing (𝓞 L) L) : L →* AdeleRing (𝓞 L) L) β))) =
      fadContentHom K (projFin K
        (Units.map (algebraMap K (AdeleRing (𝓞 K) K) : K →* AdeleRing (𝓞 K) K) (Units.map (Algebra.norm K : L →* K) β))) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_fracRelNormUnit_fadContentHom_projFin_unitsMap_algebraMap.solution
