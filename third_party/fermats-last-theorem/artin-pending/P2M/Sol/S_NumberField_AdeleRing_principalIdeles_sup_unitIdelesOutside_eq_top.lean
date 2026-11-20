import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdeles
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_IdeleClassVocab
import RequestProject.External.FLT.Artin.Theorems.Thm_IsDedekindDomain_FiniteAdeleRing_unitIdelesOutside_sup_range_eq_top
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top.lean` (source SHA-256 `02cb849faed3136a8bad6f356c8f081318fd8627fe7182290535bf4440fd90be`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_AdeleRing_principalIdeles_sup_unitIdelesOutside_eq_top

set_option autoImplicit false
open scoped nonZeroDivisors

theorem solution
    (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R))
    (hS : ∀ c : ClassGroup R, ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = c ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ∣ (I : Ideal R) → v ∈ S) :
    M4aHerbrand.principalIdeles R K ⊔ NumberField.AdeleRing.unitIdelesOutside R K S = ⊤ := by
  rw [eq_top_iff]
  rintro x -

  set π : (NumberField.AdeleRing R K)ˣ →* (IsDedekindDomain.FiniteAdeleRing R K)ˣ :=
    Units.map (RingHom.snd (NumberField.InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing R K)).toMonoidHom
    with hπ
  have hx : π x ∈ IsDedekindDomain.FiniteAdeleRing.unitIdelesOutside R K S ⊔
      (Units.map (algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) :
        K →* IsDedekindDomain.FiniteAdeleRing R K)).range := by
    rw [IsDedekindDomain.FiniteAdeleRing.unitIdelesOutside_sup_range_eq_top R K S hS]
    exact Subgroup.mem_top _
  obtain ⟨u, hu, _, ⟨a, rfl⟩, hua⟩ := Subgroup.mem_sup.1 hx

  set P : (NumberField.AdeleRing R K)ˣ :=
    Units.map (algebraMap K (NumberField.AdeleRing R K) : K →* NumberField.AdeleRing R K) a with hP
  have hPπ : π P = Units.map (algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) :
      K →* IsDedekindDomain.FiniteAdeleRing R K) a := Units.ext rfl
  have hmem : P⁻¹ * x ∈ NumberField.AdeleRing.unitIdelesOutside R K S := by
    show π (P⁻¹ * x) ∈ IsDedekindDomain.FiniteAdeleRing.unitIdelesOutside R K S
    rw [map_mul, map_inv, hPπ, ← hua, mul_comm u, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hu
  rw [← mul_inv_cancel_left P x]
  exact Subgroup.mul_mem_sup ⟨a, rfl⟩ hmem
