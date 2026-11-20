import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_HeckeCharacter_mem_iff_forall_valued_algebraMap_finiteAdeleRing_le

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_HeckeCharacter_mem_iff_forall_valued_algebraMap_finiteAdeleRing_le.lean` (source SHA-256 `64eea2e2d034aedd04dce691c34d30afc5ffa379f28505dfad774829eeea1f26`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors

theorem HeckeCharacter.mem_iff_forall_valued_algebraMap_finiteAdeleRing_le
    (K : Type*) [Field K] [NumberField K] (𝔣 : Ideal (𝓞 K)) (h𝔣 : 𝔣 ≠ ⊥) (r : 𝓞 K) :
    r ∈ 𝔣 ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔣 →
      Valued.v ((algebraMap K (FiniteAdeleRing (𝓞 K) K) (r : K)) v) ≤
        WithZero.exp (-((Associates.mk v.asIdeal).count (Associates.mk 𝔣).factors : ℤ)) := by p2m_exact_reverting @_root_.P2MW.S_HeckeCharacter_mem_iff_forall_valued_algebraMap_finiteAdeleRing_le.solution
