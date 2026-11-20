import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_LanglandsTunnell_P2_Artin_artinSymbol_fadContentHom

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_LanglandsTunnell_P2_Artin_artinSymbol_fadContentHom.lean` (source SHA-256 `3b387856101c75f1c724cfb7bebec3fe442ecb06cea68c9ecaf65fddf5ff04fe`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

open NumberField IsDedekindDomain Deep.NTSupply HeckeCharacter LanglandsTunnell.P2.Artin
open scoped nonZeroDivisors IsMulCommutative

theorem LanglandsTunnell.P2.Artin.artinSymbol_fadContentHom
    (K M : Type*) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    [IsMulCommutative (M ≃ₐ[K] M)] (𝔣 : Ideal (𝓞 K)) (u : (AdeleRing (𝓞 K) K)ˣ)
    (hu : fadContentHom K (projFin K u) ∈ coprimeToModulus K 𝔣) :
    artinSymbol K M 𝔣 ⟨fadContentHom K (projFin K u), hu⟩ =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), artinFrob K M v ^ placeOrd K (projFin K u) v := by p2m_exact_reverting @_root_.P2MW.S_LanglandsTunnell_P2_Artin_artinSymbol_fadContentHom.solution
