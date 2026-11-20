import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_MonoidHom_index_range_powMonoidHom_eq_mul_of_exact

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_MonoidHom_index_range_powMonoidHom_eq_mul_of_exact.lean` (source SHA-256 `71424e1579f0f42dcbfd041ab199d2a541be23e9f25a78d7429b6cfb2b435c27`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem MonoidHom.index_range_powMonoidHom_eq_mul_of_exact {G U F : Type*} [CommGroup G] [CommGroup U]
    [CommGroup F] (ι : U →* G) (φ : G →* F) (hι : Function.Injective ι) (hφ : Function.Surjective φ)
    (hexact : ι.range = φ.ker) {n : ℕ} (hF : ∀ x : F, x ^ n = 1 → x = 1) :
    (powMonoidHom n : G →* G).range.index
      = (powMonoidHom n : F →* F).range.index * (powMonoidHom n : U →* U).range.index := by p2m_exact_reverting @_root_.P2MW.S_MonoidHom_index_range_powMonoidHom_eq_mul_of_exact.solution
