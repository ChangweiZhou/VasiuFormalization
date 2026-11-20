import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_exists_isAdjuster_one_and_fadContentHom_projFin_eq

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_exists_isAdjuster_one_and_fadContentHom_projFin_eq.lean` (source SHA-256 `d075ec289d35293c5ef3b23005cfc8143e763a142f2b295dc4764274ede0ef39`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem HeckeCharacter.exists_isAdjuster_one_and_fadContentHom_projFin_eq
    (K : Type*) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) (J : (FractionalIdeal ((𝓞 K)⁰) K)ˣ)
    (hJ : J ∈ coprimeToModulus K 𝔣) :
    ∃ x : (AdeleRing (𝓞 K) K)ˣ, IsAdjuster K 𝔣 x 1 ∧ (x : AdeleRing (𝓞 K) K).1 = 1 ∧
      fadContentHom K (projFin K x) = J := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_exists_isAdjuster_one_and_fadContentHom_projFin_eq.solution
