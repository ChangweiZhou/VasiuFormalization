import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aHerbrand_sUnitQuot_fixedRank_eq
import RequestProject.External.FLT.Artin.Definitions.Def_Compat_Mathlib430

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aHerbrand_sUnitQuot_fixedRank_eq.lean` (source SHA-256 `badfa87508e62aa510514a29f0da28cd246c2489a4b9218d15b273c2be1bf56d`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
attribute [-simp] M4aHerbrand.IdeleGaloisDescent.mk.sizeOf_spec M4aHerbrand.IdeleGaloisDescent.mk.injEq

set_option autoImplicit false
open NumberField IsDedekindDomain

theorem M4aHerbrand.sUnitQuot_fixedRank_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (S : Finset (HeightOneSpectrum (𝓞 K)))

    (W : Set (HeightOneSpectrum (𝓞 L))) (hW : W = {w | w.under (𝓞 K) ∈ ↑S})

    (Φ : ↥(W.unit L) ≃* ↥(W.unit L))
    (hΦ : ∀ u, (((Φ u : Lˣ) : L)) = σ (((u : Lˣ) : L)))

    (T : AddSubgroup (Additive ↥(W.unit L)))
    (hT : ∀ x, x ∈ T ↔ ∃ n : ℕ, n ≠ 0 ∧ n • x = 0)

    (ψ : AddAut (Additive ↥(W.unit L) ⧸ T))
    (hψ : ∀ u, ψ (QuotientAddGroup.mk (Additive.ofMul u))
          = QuotientAddGroup.mk (Additive.ofMul (Φ u)))

    (π : Equiv.Perm ↥W)
    (hπ : ∀ w, (π w).1.asIdeal = Ideal.map ((galRestrict (𝓞 K) K L (𝓞 L)) σ) w.1.asIdeal)
    (πl : AddAut (↥W → ℤ)) (hπl : ∀ f w, πl f w = f (π.symm w))

    (ρ : Equiv.Perm (InfinitePlace L)) (hρ : ∀ v, ρ v = v.comap (σ.symm : L →+* L))
    (ρl : AddAut (InfinitePlace L → ℤ)) (hρl : ∀ f v, ρl f v = f (ρ.symm v)) :
    ∀ e : ℕ,
      Module.finrank ℤ ↥(LinearMap.ker (((ψ ^ e) : AddAut _).toAddMonoidHom.toIntLinearMap - LinearMap.id)) + 1
        = Module.finrank ℤ ↥(LinearMap.ker (((πl ^ e) : AddAut _).toAddMonoidHom.toIntLinearMap - LinearMap.id))
          + Module.finrank ℤ ↥(LinearMap.ker (((ρl ^ e) : AddAut _).toAddMonoidHom.toIntLinearMap - LinearMap.id)) := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_sUnitQuot_fixedRank_eq.solution
