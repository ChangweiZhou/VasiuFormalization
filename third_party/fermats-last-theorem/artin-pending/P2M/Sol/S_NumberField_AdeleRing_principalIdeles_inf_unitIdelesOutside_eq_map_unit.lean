import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_IdeleClassVocab
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import RequestProject.External.FLT.P2MUtil

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `P2M/Sol/S_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit.lean` (source SHA-256 `06e5295b3f952408cfae1c2b76edad9ff919465efaf77a9e5a5683914a86e309`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
namespace P2MW.S_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit

set_option autoImplicit false

theorem solution
    (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    M4aHerbrand.principalIdeles R K ⊓ NumberField.AdeleRing.unitIdelesOutside R K S
      = (S.unit K).map (Units.map (algebraMap K (NumberField.AdeleRing R K) :
          K →* NumberField.AdeleRing R K)) := by

  have hval : ∀ (k : K) (v : IsDedekindDomain.HeightOneSpectrum R),
      Valued.v ((algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) k) v) = v.valuation K k :=
    fun k v => IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k

  have hunit : ∀ (u : Kˣ) (v : IsDedekindDomain.HeightOneSpectrum R),
      ((algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) (u : K)) v ∈ v.adicCompletionIntegers K ∧
        (algebraMap K (IsDedekindDomain.FiniteAdeleRing R K) ((u⁻¹ : Kˣ) : K)) v
          ∈ v.adicCompletionIntegers K)
        ↔ v.valuation K (u : K) = 1 := by
    intro u v
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, hval, hval,
      Units.val_inv_eq_inv_val, map_inv₀]
    have h0 : v.valuation K (u : K) ≠ 0 := (Valuation.ne_zero_iff _).2 u.ne_zero
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)
    · intro h
      rw [h, inv_one]
      exact ⟨le_rfl, le_rfl⟩
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨u, rfl⟩ : ∃ u : Kˣ,
        Units.map (algebraMap K (NumberField.AdeleRing R K) : K →* NumberField.AdeleRing R K) u = x := h1
    have h2' := (IsDedekindDomain.FiniteAdeleRing.mem_unitIdelesOutside_iff S _).1
      ((NumberField.AdeleRing.mem_unitIdelesOutside_iff S _).1 h2)
    exact ⟨u, fun v hv => (hunit u v).1 (h2' v hv), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine Subgroup.mem_inf.2 ⟨⟨u, rfl⟩, ?_⟩
    exact (NumberField.AdeleRing.mem_unitIdelesOutside_iff S _).2
      ((IsDedekindDomain.FiniteAdeleRing.mem_unitIdelesOutside_iff S _).2
        (fun v hv => (hunit u v).2 (hu v hv)))
