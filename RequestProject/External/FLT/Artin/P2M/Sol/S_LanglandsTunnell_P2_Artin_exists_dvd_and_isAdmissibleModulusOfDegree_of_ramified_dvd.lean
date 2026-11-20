import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_LanglandsTunnell_ArtinCoreCTM
import RequestProject.External.FLT.Artin.Definitions.Def_NormIndex_AdmissibleExpOfDegree
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_LanglandsTunnell_P2_Artin_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd.lean` (source SHA-256 `ea02f5746c7cbc9e07b6b591bc70dccbf946fd5228f2e420206700c47dae277d`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_LanglandsTunnell_P2_Artin_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd

set_option autoImplicit false
open NumberField IsDedekindDomain LanglandsTunnell.P2.Artin

theorem solution
    (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
    (𝔣 : Ideal (𝓞 E)) (h𝔣 : 𝔣 ≠ ⊥)
    (hram : ∀ v : HeightOneSpectrum (𝓞 E), (primeAbove E F v).inertia (F ≃ₐ[E] F) ≠ ⊥ → v.asIdeal ∣ 𝔣) (n : ℕ) :
    ∃ 𝔣' : Ideal (𝓞 E), 𝔣 ∣ 𝔣' ∧ (∀ v : HeightOneSpectrum (𝓞 E), v.asIdeal ∣ 𝔣' → v.asIdeal ∣ 𝔣) ∧
      NumberField.NormIndex.IsAdmissibleModulusOfDegree E F n 𝔣' := by
  classical

  have hfin : {v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ 𝔣}.Finite := Ideal.finite_factors h𝔣
  set N : ℕ := 1 + hfin.toFinset.sup (fun v => NumberField.NormIndex.admissibleExpOfDegree E n v) with hN
  have hN1 : 1 ≤ N := Nat.le_add_right _ _
  refine ⟨𝔣 ^ N, dvd_pow_self 𝔣 (by omega), fun v hv => ?_, ?_, fun v hv => ?_⟩
  · exact (Ideal.prime_of_isPrime v.ne_bot v.isPrime).dvd_of_dvd_pow hv
  · exact pow_ne_zero _ h𝔣
  · have hv𝔣 : v.asIdeal ∣ 𝔣 := hram v hv
    have hle : NumberField.NormIndex.admissibleExpOfDegree E n v ≤ N := by
      have : NumberField.NormIndex.admissibleExpOfDegree E n v
          ≤ hfin.toFinset.sup (fun v => NumberField.NormIndex.admissibleExpOfDegree E n v) :=
        Finset.le_sup (f := fun v => NumberField.NormIndex.admissibleExpOfDegree E n v) (hfin.mem_toFinset.mpr hv𝔣)
      omega
    exact (pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd hv𝔣 N)
