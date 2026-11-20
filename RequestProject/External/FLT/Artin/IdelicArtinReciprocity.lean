import RequestProject.External.FLT.Artin.Theorems.Thm_LanglandsTunnell_P2_Artin_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd

/-!
# Global abelian (idelic Artin) reciprocity — port from the FLT donor

Target of this port: the donor theorem
`NumberField.exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank`
of Anthropic's `fermats-last-theorem` at commit `6e837e75` (Lean 4.33.1 / Mathlib v4.33,
Apache-2.0): for an abelian Galois extension `F/E` of number fields and an admissible modulus `𝔣`
of degree `[F : E]`, there is a surjective homomorphism `r : 𝔸_E^× →* Gal(F/E)` whose kernel is
`E^× · N_{F/E}(𝔸_F^×)` and which sends an `𝔣`-adjusted idele `u` to
`∏ᶠ_v Frob_v ^ ord_v(u)`.

The donor files are copied under `RequestProject/External/FLT/Artin/{Definitions,Theorems,P2M}`
with a per-file provenance header (source path and SHA-256), the donor `LICENSE`, `NOTICE` and
`ATTRIBUTION.md`; Mathlib v4.33 → v4.28 adaptations are marked `-- PORT:` in each file and the
shared backports live in `Compat.lean` (finite-support predicate, Dedekind-domain lemma) and
`CompatPlaces.lean` (v4.33 `WithAbs`/`WithVal`/completion accessors emulated as identities on the
v4.28 type synonyms, primed ramification indices / inertia degrees, `HeightOneSpectrum.comap` and
`.under`).

## Main results of this file

* `exists_ramified_modulus` — a nonzero ideal of `𝓞 E` divisible by every prime of `E` whose
  inertia group in `Gal(F/E)` is nontrivial (the contraction of the relative different);
* `exists_isAdmissibleModulusOfDegree` — **an admissible modulus of any degree exists**, which
  discharges the admissibility hypothesis of the donor theorem.  It combines the above with the
  ported donor theorem `LanglandsTunnell.P2.Artin.exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd`.

## STATUS (2026-11-20)

Closure of the target theorem in the donor import graph: 327 modules (61 definition modules,
133 `P2M/Sol` proof modules, 132 theorem wrappers, `P2M.Util`), 94,098 lines; plus 2 modules for the
admissible-modulus theorem.

Ported and compiling on Lean/Mathlib 4.28 (committed in this directory):
* `Compat`, `CompatPlaces` (compatibility layer, new);
* `Definitions/Def_NarrowRayClassGroup`, `Def_LanglandsTunnell_ArtinFrobenius`,
  `Def_M4aHerbrand_IdeleClassVocab`, `Def_LanglandsTunnell_ArtinCoreCTM`,
  `Def_PrimeNormIndex_AdmissibleExpAt`, `Def_NormIndex_AdmissibleExpOfDegree`;
* `P2M/Sol/S_…_exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd` and its
  `Theorems/Thm_…` wrapper;
* this file.

Remaining: every other module of the closure.  Their unmodified (import-rewritten) copies, with
the per-module status recorded in `third_party/fermats-last-theorem/artin-pending/INVENTORY.md`,
are kept outside the `RequestProject` library so that they do not enter the default build target.
The main blockers, by API family (all are Mathlib v4.29–v4.33 refactors absent from v4.28):
1. `Rep` was re-founded on `Representation.IntertwiningMap` (`Rep.ofHom`, `Rep.hom_ext`, …):
   blocks `Def_GroupCohomology_RepPi`, `Def_GroupCohomology_TateCohomology` and the Tate/Herbrand
   cohomology layer (68 modules mention `Rep`);
2. the new localisation-based `Ideal.ramificationIdx`/`Ideal.inertiaDeg` (`q.inertiaDeg R`,
   `inertiaDeg'_eq_inertiaDeg`) — only the primed (classical) names are emulated here;
3. `Valuation.restrict`/`MonoidWithZeroHom.ValueGroup₀` and the structure-wrapped completions,
   partially emulated (enough for `Def_NumberField_PlaceTransport`,
   `Def_NumberField_InfinitePlaceTransport`, `Def_DedekindDomain_AdicValuation_InlineSpecific`);
4. `RestrictedProduct` units API, `InfinitePlace.Completion` instance paths, `#guard_msgs` gates.

The statement layer of the target theorem (the 34 definition modules closing
`Def_M4aHerbrand_GenuineDescent`, `Def_LanglandsTunnell_ArtinCoreCTM` and
`Def_NormIndex_AdmissibleExpOfDegree`) needs no `Rep` and is the next milestone; the
reciprocity theorem itself is **not** yet available on 4.28 and is not asserted anywhere.
-/

open NumberField IsDedekindDomain LanglandsTunnell.P2.Artin

namespace VasiuFLT.ArtinReciprocity

variable (E F : Type*) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]
  [IsGalois E F]

attribute [local instance] Ideal.Quotient.field in
/-- A prime of `E` whose (chosen) prime above it in `F` has nontrivial inertia is ramified:
the ramification index is at least `2`. -/
theorem two_le_ramificationIdx (v : HeightOneSpectrum (𝓞 E))
    (h : (primeAbove E F v).inertia (F ≃ₐ[E] F) ≠ ⊥) :
    2 ≤ Ideal.ramificationIdx (algebraMap (𝓞 E) (𝓞 F)) v.asIdeal (primeAbove E F v) := by
  have hcard := Ideal.card_inertia_eq_ramificationIdxIn (G := F ≃ₐ[E] F) v.asIdeal v.ne_bot
    (primeAbove E F v)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal (primeAbove E F v) (F ≃ₐ[E] F)]
    at hcard
  rw [← hcard]
  have := (Subgroup.one_lt_card_iff_ne_bot _).2 h
  omega

/-- A ramified prime divides the relative different `𝔇_{F/E}`. -/
theorem primeAbove_dvd_differentIdeal (v : HeightOneSpectrum (𝓞 E))
    (h : (primeAbove E F v).inertia (F ≃ₐ[E] F) ≠ ⊥) :
    primeAbove E F v ∣ differentIdeal (𝓞 E) (𝓞 F) := by
  have he := two_le_ramificationIdx E F v h
  have hP : primeAbove E F v ^ Ideal.ramificationIdx (algebraMap (𝓞 E) (𝓞 F)) v.asIdeal
      (primeAbove E F v) ∣ v.asIdeal.map (algebraMap (𝓞 E) (𝓞 F)) :=
    Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx
  have := pow_sub_one_dvd_differentIdeal_aux (𝓞 E) E F (primeAbove E F v) (by omega) v.ne_bot hP
  exact (dvd_pow_self _ (by omega)).trans this

/-- The relative different of `𝓞 F / 𝓞 E` is nonzero. -/
theorem differentIdeal_ringOfIntegers_ne_bot : differentIdeal (𝓞 E) (𝓞 F) ≠ ⊥ := by
  rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := F), coeIdeal_differentIdeal (𝓞 E) E]
  simp

/-- A nonzero modulus of `E` divisible by every prime with nontrivial inertia in `F/E`:
the contraction of the relative different. -/
theorem exists_ramified_modulus : ∃ 𝔣 : Ideal (𝓞 E), 𝔣 ≠ ⊥ ∧
    ∀ v : HeightOneSpectrum (𝓞 E), (primeAbove E F v).inertia (F ≃ₐ[E] F) ≠ ⊥ →
      v.asIdeal ∣ 𝔣 := by
  refine ⟨(differentIdeal (𝓞 E) (𝓞 F)).comap (algebraMap (𝓞 E) (𝓞 F)), ?_, fun v hv => ?_⟩
  · obtain ⟨x, hx, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (differentIdeal_ringOfIntegers_ne_bot E F)
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  · rw [Ideal.dvd_iff_le]
    have h1 := Ideal.le_of_dvd (primeAbove_dvd_differentIdeal E F v hv)
    calc (differentIdeal (𝓞 E) (𝓞 F)).comap (algebraMap (𝓞 E) (𝓞 F))
        ≤ (primeAbove E F v).comap (algebraMap (𝓞 E) (𝓞 F)) := Ideal.comap_mono h1
      _ = v.asIdeal := under_primeAbove E F v

/-- **Existence of an admissible modulus.**  For a Galois extension `F/E` of number fields and
any `n`, there is an ideal `𝔣` of `𝓞 E` that is admissible of degree `n` in the sense of the
donor (`NumberField.NormIndex.IsAdmissibleModulusOfDegree`).  With `n = [F : E]` this discharges
the admissibility hypothesis of the donor's idelic Artin reciprocity theorem. -/
theorem exists_isAdmissibleModulusOfDegree (n : ℕ) :
    ∃ 𝔣 : Ideal (𝓞 E), NumberField.NormIndex.IsAdmissibleModulusOfDegree E F n 𝔣 := by
  obtain ⟨𝔣, h0, hram⟩ := exists_ramified_modulus E F
  obtain ⟨𝔣', -, -, h⟩ :=
    exists_dvd_and_isAdmissibleModulusOfDegree_of_ramified_dvd E F 𝔣 h0 hram n
  exact ⟨𝔣', h⟩

end VasiuFLT.ArtinReciprocity
