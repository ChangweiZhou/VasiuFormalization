import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Flat.Localization

/-
The two sections in the namespace `NormalDVR.Donor` are copied from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2`, files
`P2M/Sol/S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes.lean` and
`P2M/Sol/S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes.lean`,
under Apache-2.0 (Copyright 2026 Anthropic, PBC).
See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the namespaces are renamed and the imports narrowed, so this file compiles without
all of Mathlib. The same lemmas are ported in full in `RequestProject/External/FLT/WeilExtension/`;
those copies import all of Mathlib.
-/

/-!
# Extending maps into normal noetherian rings from discrete valuation rings

* `NormalDVR.existsUnique_extension_of_dvr_extension`: if every `O`-algebra map `B → L` extends over
  every discrete valuation ring with fraction field `L`, then for a noetherian integrally closed
  domain `A` with fraction field `L`, every `B → L` factors uniquely through `A`.
* `NormalDVR.exists_lift_tensor_fractionRing`: the global form. `A` is a noetherian flat algebra
  over a domain `O` whose local rings at maximal ideals are integrally closed domains (no domain or
  connectedness hypothesis on `A`). If `O`-algebra maps from `B` to fields extend over discrete
  valuation rings, then every `B → A ⊗[O] Frac O` factors through `A`.

These are the algebraic part of step 1 of `docs/VASIU_ROADMAP_20261225.md`.
-/
namespace NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes

open IsLocalRing

namespace Ws10Flat

section Local

variable {B : Type*} [CommRing B]

theorem exists_maximalIdeal_eq_colon_of_eq_radical_colon [IsNoetherianRing B] [IsLocalRing B]
    {I : Ideal B} {y : B} (h : maximalIdeal B = (I.colon {y}).radical) :
    ∃ y' : B, maximalIdeal B = I.colon {y'} := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, maximalIdeal B ^ n ≤ I.colon {y} :=
    Ideal.exists_pow_le_of_le_radical_of_fg h.le (IsNoetherian.noetherian _)
  have hex : ∃ k : ℕ, maximalIdeal B ^ k ≤ I.colon {y} := ⟨n, hn⟩
  set k := Nat.find hex with hk_def
  have hk : maximalIdeal B ^ k ≤ I.colon {y} := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero, Ideal.one_eq_top, top_le_iff] at hk

    rw [hk, Ideal.radical_top] at h
    exact (maximalIdeal.isMaximal B).ne_top h
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : ¬ maximalIdeal B ^ j ≤ I.colon {y} := Nat.find_min hex (by omega)
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ maximalIdeal B ^ j, s ∉ I.colon {y} := SetLike.not_le_iff_exists.mp hlt
  refine ⟨s * y, le_antisymm ?_ ?_⟩
  · intro m hm
    rw [Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
    have : m * s ∈ maximalIdeal B ^ k := by
      rw [hj, pow_succ']
      exact Ideal.mul_mem_mul hm hs
    simpa [Submodule.mem_colon_singleton] using! hk this
  · refine IsLocalRing.le_maximalIdeal fun htop => hsy ?_
    have h1 : (1 : B) ∈ I.colon {s * y} := by rw [htop]; trivial
    simpa [Submodule.mem_colon_singleton] using! h1

theorem colon_bot_quotient_mk_eq (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = (Ideal.span {x}).colon {y}) :
    IsDiscreteValuationRing B := by
  classical
  have h' : ∀ b : B, b ∈ maximalIdeal B ↔ b * y ∈ Ideal.span {x} := fun b => by
    rw [h, Submodule.mem_colon_singleton, smul_eq_mul]
  have h1 : (1 : B) ∉ maximalIdeal B := fun h1 =>
    (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hy : y ∉ Ideal.span {x} := fun hy => h1 ((h' 1).mpr (by simpa using! hy))
  have hy0 : y ≠ 0 := by rintro rfl; exact hy (Ideal.zero_mem _)

  have key : ∀ m : B, m ∈ maximalIdeal B → ∃ b : B, m * y = x * b := fun m hm => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((h' m).mp hm)
    exact ⟨b, by rw [← hb, mul_comm]⟩
  choose! b hb using key

  have hnf : ¬ IsField B := by
    intro hF
    apply hy
    obtain ⟨xi, hxi⟩ := hF.mul_inv_cancel hx
    exact Ideal.mem_span_singleton'.mpr ⟨y * xi, by rw [mul_assoc, mul_comm xi x, hxi, mul_one]⟩
  by_cases hcase : ∃ m ∈ maximalIdeal B, b m ∉ maximalIdeal B
  ·
    obtain ⟨m, hm, hbm⟩ := hcase
    have hu : IsUnit (b m) := by
      by_contra hu; exact hbm ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    obtain ⟨u, hu'⟩ := hu
    set n : B := m * ↑u⁻¹ with hn_def
    have hxn : x = y * n := by
      have e := hb m hm
      rw [← hu'] at e
      calc x = x * ↑u * ↑u⁻¹ := by simp
        _ = m * y * ↑u⁻¹ := by rw [e]
        _ = y * n := by ring
    have hn : n ∈ maximalIdeal B := Ideal.mul_mem_right _ _ hm
    have hprinc : (maximalIdeal B).IsPrincipal := by
      refine ⟨⟨n, le_antisymm ?_ ?_⟩⟩
      · intro m' hm'
        have e := hb m' hm'
        rw [hxn] at e
        have : m' = n * b m' := by
          have e' : y * m' = y * (n * b m') := by rw [mul_comm y m', e]; ring
          exact mul_left_cancel₀ hy0 e'
        rw [this]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self n)
      · rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
        exact hn
    exact ((IsDiscreteValuationRing.TFAE B hnf).out 1 5).mpr hprinc
  ·
    push Not at hcase
    exfalso
    let K := FractionRing B
    have hinj : Function.Injective (algebraMap B K) := IsFractionRing.injective B K
    have hxK : algebraMap B K x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
    let z : K := algebraMap B K y / algebraMap B K x
    let N : Submodule B K := IsLocalization.coeSubmodule K (maximalIdeal B)
    have hNfg : N.FG := Submodule.FG.map _ (IsNoetherian.noetherian _)
    have hNne : N ≠ ⊥ := by
      intro hN
      have : maximalIdeal B = ⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun m hm => ?_
        have hmN : algebraMap B K m ∈ N := ⟨m, hm, rfl⟩
        rw [hN, Submodule.mem_bot] at hmN
        exact hinj (by rw [hmN, map_zero])
      exact hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr this)
    have hz : ∀ v ∈ N, z • v ∈ N := by
      rintro _ ⟨m, hm, rfl⟩
      refine ⟨b m, hcase m hm, ?_⟩
      have e := hb m hm
      change algebraMap B K (b m) = z • algebraMap B K m
      rw [smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hxK, ← map_mul, ← map_mul]
      congr 1
      rw [mul_comm (b m) x, ← e, mul_comm]
    have hzint : IsIntegral B z := isIntegral_of_smul_mem_submodule N hNne hNfg z hz
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzint
    apply hy
    refine Ideal.mem_span_singleton'.mpr ⟨c, hinj ?_⟩
    rw [map_mul, hc, div_mul_cancel₀ _ hxK]

theorem isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon
    {x y : B} (hx : x ≠ 0) (h : maximalIdeal B = ((Ideal.span {x}).colon {y}).radical) :
    IsDiscreteValuationRing B := by
  obtain ⟨y', hy'⟩ := exists_maximalIdeal_eq_colon_of_eq_radical_colon h
  exact isDiscreteValuationRing_of_maximalIdeal_eq_colon hx hy'

theorem isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (h : maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B := by
  have h' : IsAssociatedPrime (maximalIdeal B) (B ⧸ Ideal.span {x}) := h
  obtain ⟨z, hz⟩ := h'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon hx (y := y) ?_
  rw [hz, colon_bot_quotient_mk_eq]

end Local

end Ws10Flat

theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [IsLocalRing B]
    {x : B} (hx : x ≠ 0)
    (h : IsLocalRing.maximalIdeal B ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing B :=
  Ws10Flat.isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes hx h

end NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes
namespace NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes

open IsLocalRing

namespace Ws10Flat

theorem colon_bot_quotient_mk_eq {B : Type*} [CommRing B] (I : Ideal B) (y : B) :
    (⊥ : Submodule B (B ⧸ I)).colon {Ideal.Quotient.mk I y} = I.colon {y} := by
  ext r
  have hr : r • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (r * y) := by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot, hr,
    Ideal.Quotient.eq_zero_iff_mem, smul_eq_mul]

section Global

variable {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]

theorem isDiscreteValuationRing_localization_of_mem_associatedPrimes
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) := by
  classical
  set Bp := Localization.AtPrime P
  have hle := P.primeCompl_le_nonZeroDivisors
  haveI : IsIntegrallyClosed Bp := isIntegrallyClosed_of_isLocalization Bp P.primeCompl hle
  have hinj : Function.Injective (algebraMap B Bp) := IsLocalization.injective Bp hle

  have hP' : IsAssociatedPrime P (B ⧸ Ideal.span {x}) := hP
  obtain ⟨z, hz⟩ := hP'.eq_radical_colon
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hPJ : P = ((Ideal.span {x}).colon {y}).radical := by
    rw [hz, colon_bot_quotient_mk_eq]
  have hmemP : ∀ m : B, m ∈ P ↔ ∃ k : ℕ, m ^ k * y ∈ Ideal.span {x} := fun m => by
    rw [hPJ]
    simp only [Ideal.mem_radical_iff, Submodule.mem_colon_singleton, smul_eq_mul]

  have hx' : algebraMap B Bp x ≠ 0 := fun e => hx (hinj (by rw [e, map_zero]))
  suffices heq : maximalIdeal Bp =
      ((Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y}).radical by
    -- Vasiu port: the pinned Mathlib's `IsAssociatedPrime` is the exact annihilator, not its
    -- radical, so the donor's radical-colon criterion is applied directly.
    exact NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_of_maximalIdeal_mem_associatedPrimes.Ws10Flat.isDiscreteValuationRing_of_maximalIdeal_eq_radical_colon
      hx' heq
  apply le_antisymm
  ·
    intro q hq
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq ⊢
    have hm : m ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff Bp P m s).mp hq
    obtain ⟨k, hk⟩ := (hmemP m).mp hm
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hk
    rw [Ideal.mem_radical_iff]
    refine ⟨k, ?_⟩
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton']
    refine ⟨IsLocalization.mk' Bp c (s ^ k), ?_⟩
    rw [← IsLocalization.mk'_one (M := P.primeCompl) Bp x,
      ← IsLocalization.mk'_one (M := P.primeCompl) Bp y, ← IsLocalization.mk'_pow,
      ← IsLocalization.mk'_mul, ← IsLocalization.mk'_mul, hc]
  ·
    refine (Ideal.IsPrime.radical_le_iff inferInstance).mpr (IsLocalRing.le_maximalIdeal ?_)
    intro htop
    have h1 : (1 : Bp) ∈ (Ideal.span {algebraMap B Bp x}).colon {algebraMap B Bp y} := by
      rw [htop]; trivial
    rw [Submodule.mem_colon_singleton, one_smul, Ideal.mem_span_singleton'] at h1
    obtain ⟨q, hq⟩ := h1
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl q
    dsimp only at hq

    have e : algebraMap B Bp (c * x) = algebraMap B Bp (s * y) := by
      rw [map_mul, map_mul, ← hq, ← IsLocalization.mk'_spec Bp c s]
      ring
    have e' : c * x = ↑s * y := hinj e
    have hsP : (s : B) ∈ P := (hmemP s).mpr ⟨1, by rw [pow_one, ← e']; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x)⟩
    exact s.2 hsP

end Global

end Ws10Flat

theorem solution
    {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    {x : B} (hx : x ≠ 0) (P : Ideal B) [P.IsPrime]
    (hP : P ∈ associatedPrimes B (B ⧸ Ideal.span {x})) :
    IsDiscreteValuationRing (Localization.AtPrime P) :=
  Ws10Flat.isDiscreteValuationRing_localization_of_mem_associatedPrimes hx P hP

end NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes

namespace NormalDVR
universe u

/-- Hartogs step: an element of the fraction field lying in every DVR over `A` lies in `A`. -/
theorem mem_range_of_forall_dvr {A L : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Field L] [Algebra A L] [IsFractionRing A L] (x : L)
    (hx : ∀ (P : Ideal A) [P.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime P)],
      ∃ r s : A, s ∉ P ∧ x * algebraMap A L s = algebraMap A L r) :
    ∃ a : A, algebraMap A L a = x := by
  classical
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap A L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hb0
  by_cases hab : b ∣ a
  · obtain ⟨d, rfl⟩ := hab
    exact ⟨d, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩
  exfalso
  have ha : Ideal.Quotient.mk (Ideal.span {b}) a ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ ha
  haveI := hp.isPrime
  haveI : IsDiscreteValuationRing (Localization.AtPrime p) :=
    NormalDVR.Donor.S_IsIntegrallyClosed_isDiscreteValuationRing_localization_of_mem_associatedPrimes.solution
      hb0 p hp
  obtain ⟨r, s, hs, hrs⟩ := hx p
  have hsa : s * a = b * r := by
    apply IsFractionRing.injective A L
    rw [map_mul, map_mul, ← hrs]
    field_simp
  refine hs (hle ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  exact ⟨r, hsa⟩

/-- Affine core of the M1 shortcut.  `B` = coordinate ring of the full modular model over the
base `O`; `hDVR` is the ring form of `awayOriginalFull_existsUnique_DVR_extension`.  Every
generic point of an affine noetherian normal test scheme `Spec A` then extends uniquely. -/
theorem existsUnique_extension_of_dvr_extension {O A L B : Type} [CommRing O]
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Algebra O A]
    [Field L] [Algebra A L] [IsFractionRing A L] [Algebra O L] [IsScalarTower O A L]
    [CommRing B] [Algebra O B]
    (hDVR : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [Algebra O R] [Algebra R L] [IsFractionRing R L] [IsScalarTower O R L]
      (h : B →ₐ[O] L), ∃ s : B →ₐ[O] R, ∀ b, algebraMap R L (s b) = h b)
    (g : B →ₐ[O] L) :
    ∃! f : B →ₐ[O] A, ∀ b, algebraMap A L (f b) = g b := by
  classical
  have hinj : Function.Injective (algebraMap A L) := IsFractionRing.injective A L
  have hmem : ∀ b, ∃ a : A, algebraMap A L a = g b := by
    intro b
    refine mem_range_of_forall_dvr (g b) ?_
    intro P _ _
    letI : Algebra (Localization.AtPrime P) L :=
      (IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
        (g := algebraMap A L) (fun y => by
          refine IsUnit.mk0 _ ?_
          intro h0
          exact y.2 (by
            have : (y : A) = 0 := hinj (by rw [h0, map_zero])
            rw [this]; exact P.zero_mem))).toAlgebra
    haveI : IsScalarTower A (Localization.AtPrime P) L :=
      IsScalarTower.of_algebraMap_eq fun a => by
        rw [RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq]
    haveI : IsFractionRing (Localization.AtPrime P) L :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl
        (Localization.AtPrime P) L
    haveI : IsScalarTower O (Localization.AtPrime P) L :=
      IsScalarTower.of_algebraMap_eq fun o => by
        rw [IsScalarTower.algebraMap_apply O A L,
          IsScalarTower.algebraMap_apply A (Localization.AtPrime P) L,
          ← IsScalarTower.algebraMap_apply O A (Localization.AtPrime P)]
    obtain ⟨s, hs⟩ := hDVR (Localization.AtPrime P) g
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj P.primeCompl (s b)
    refine ⟨r, t, t.2, ?_⟩
    have := congrArg (algebraMap (Localization.AtPrime P) L) hrt
    rw [map_mul, hs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact this
  choose f hf using hmem
  refine ⟨{ toFun := f, map_one' := hinj (by rw [hf, map_one, map_one]),
            map_mul' := fun x y => hinj (by rw [map_mul, hf, hf, hf, map_mul]),
            map_zero' := hinj (by rw [hf, map_zero, map_zero]),
            map_add' := fun x y => hinj (by rw [map_add, hf, hf, hf, map_add]),
            commutes' := fun o => hinj (by
              rw [hf, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }, hf, ?_⟩
  intro f' hf'
  ext b
  exact hinj ((hf' b).trans (hf b).symm)

open TensorProduct in
/-- **Maps to `A ⊗ Frac O` descend to `A`** when `A` is noetherian and flat over the domain `O`
with integrally closed local domains as localizations, and the source `B` has the extension
property for discrete valuation rings over `O`. -/
theorem exists_lift_tensor_fractionRing {O A B : Type} [CommRing O] [IsDomain O]
    [CommRing A] [IsNoetherianRing A] [Algebra O A] [Module.Flat O A]
    (hA : ∀ P : Ideal A, ∀ _ : P.IsMaximal, IsDomain (Localization.AtPrime P) ∧
      IsIntegrallyClosed (Localization.AtPrime P))
    [CommRing B] [Algebra O B]
    (hDVR : ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
      [Algebra O R] [Algebra O L] [Algebra R L] [IsFractionRing R L] [IsScalarTower O R L]
      (h : B →ₐ[O] L), ∃ s : B →ₐ[O] R, ∀ b, algebraMap R L (s b) = h b)
    (g : B →ₐ[O] A ⊗[O] FractionRing O) (b : B) :
    ∃ a : A, a ⊗ₜ[O] (1 : FractionRing O) = g b := by
  classical
  obtain ⟨⟨a, ⟨_, d, hd, rfl⟩⟩, had⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid A (nonZeroDivisors O)) (g b)
  -- `had : g b * (d ⊗ 1) = a ⊗ 1`; it suffices that `d ∣ a` in `A`
  suffices hdiv : a ∈ Ideal.span {algebraMap O A d} by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hdiv
    refine ⟨c, ?_⟩
    have hu : IsUnit (algebraMap A (A ⊗[O] FractionRing O) (algebraMap O A d)) :=
      IsLocalization.map_units (A ⊗[O] FractionRing O)
        (⟨_, d, hd, rfl⟩ : Algebra.algebraMapSubmonoid A (nonZeroDivisors O))
    apply hu.mul_right_cancel
    refine Eq.trans ?_ had.symm
    change algebraMap A (A ⊗[O] FractionRing O) c * _ = _
    rw [← map_mul, mul_comm]
  refine Ideal.mem_of_localization_maximal fun P hP => ?_
  obtain ⟨hdom, hic⟩ := hA P hP
  haveI : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  haveI : Module.Flat O (Localization.AtPrime P) := Module.Flat.trans O A _
  let L := FractionRing (Localization.AtPrime P)
  have hinjL : Function.Injective (algebraMap (Localization.AtPrime P) L) :=
    IsFractionRing.injective _ _
  have hOinj : Function.Injective (algebraMap O (Localization.AtPrime P)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hreg : Function.Injective
        (LinearMap.lTensor (Localization.AtPrime P) (LinearMap.lsmul O O x)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.lsmul_injective hx0)
    have h10 : (1 : Localization.AtPrime P) = 0 := by
      have h1 : (1 : Localization.AtPrime P) ⊗ₜ[O] (1 : O) = 0 := by
        apply hreg
        rw [LinearMap.lTensor_tmul, map_zero, LinearMap.lsmul_apply, smul_eq_mul, mul_one,
          ← mul_one x, ← smul_eq_mul, ← TensorProduct.smul_tmul, Algebra.smul_def, hx, zero_mul,
          TensorProduct.zero_tmul]
      simpa using congrArg (TensorProduct.rid O (Localization.AtPrime P)) h1
    exact one_ne_zero h10
  have hunit : ∀ y : nonZeroDivisors O, IsUnit (algebraMap O L y) := fun y => by
    refine IsUnit.mk0 _ fun h0 => nonZeroDivisors.coe_ne_zero y (hOinj (hinjL ?_))
    rw [← IsScalarTower.algebraMap_apply, h0, map_zero, map_zero]
  let k : FractionRing O →ₐ[O] L := IsLocalization.liftAlgHom (M := nonZeroDivisors O)
    (f := Algebra.ofId O L) hunit
  let m : A ⊗[O] FractionRing O →ₐ[O] L :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom O A L) k fun _ _ => Commute.all _ _
  obtain ⟨f, hf, -⟩ := existsUnique_extension_of_dvr_extension
    (A := Localization.AtPrime P) (L := L)
    (fun R _ _ _ _ _ _ _ h => hDVR R L h) (m.comp g)
  have key : algebraMap A (Localization.AtPrime P) a =
      f b * algebraMap A (Localization.AtPrime P) (algebraMap O A d) := by
    apply hinjL
    have h1 := congrArg m had
    rw [map_mul] at h1
    have h2 : ∀ x : A, m (algebraMap A (A ⊗[O] FractionRing O) x) = algebraMap A L x := fun x => by
      change m (x ⊗ₜ 1) = _
      simp [m]
    rw [h2, h2] at h1
    rw [map_mul, hf b, ← IsScalarTower.algebraMap_apply A, ← IsScalarTower.algebraMap_apply A]
    exact h1.symm
  rw [key]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

open TensorProduct in
/-- `NormalDVR.exists_lift_tensor_fractionRing`, packaged as an `O`-algebra map `B → A`. -/
theorem exists_algHom_lift_tensor_fractionRing {O A B : Type} [CommRing O] [IsDomain O]
    [CommRing A] [IsNoetherianRing A] [Algebra O A] [Module.Flat O A]
    (hA : ∀ P : Ideal A, ∀ _ : P.IsMaximal, IsDomain (Localization.AtPrime P) ∧
      IsIntegrallyClosed (Localization.AtPrime P))
    [CommRing B] [Algebra O B]
    (hDVR : ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
      [Algebra O R] [Algebra O L] [Algebra R L] [IsFractionRing R L] [IsScalarTower O R L]
      (h : B →ₐ[O] L), ∃ s : B →ₐ[O] R, ∀ b, algebraMap R L (s b) = h b)
    (g : B →ₐ[O] A ⊗[O] FractionRing O) :
    ∃ φ : B →ₐ[O] A, ∀ b, φ b ⊗ₜ[O] (1 : FractionRing O) = g b := by
  have hinj : Function.Injective
      (algebraMap A (A ⊗[O] FractionRing O)) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
      (Algebra.linearMap O (FractionRing O)) (IsFractionRing.injective O (FractionRing O))
    intro a a' haa'
    refine (TensorProduct.rid O A).symm.injective (h ?_)
    simpa using haa'
  choose f hf using exists_lift_tensor_fractionRing hA hDVR g
  replace hf : ∀ b, algebraMap A (A ⊗[O] FractionRing O) (f b) = g b := hf
  exact ⟨{ toFun := f, map_one' := hinj (by rw [hf, map_one, map_one]),
            map_mul' := fun x y => hinj (by rw [map_mul, hf, hf, hf, map_mul]),
            map_zero' := hinj (by rw [hf, map_zero, map_zero]),
            map_add' := fun x y => hinj (by rw [map_add, hf, hf, hf, map_add]),
            commutes' := fun o => hinj (by
              rw [hf, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]) }, hf⟩

end NormalDVR
#print axioms NormalDVR.existsUnique_extension_of_dvr_extension
#print axioms NormalDVR.exists_lift_tensor_fractionRing
#print axioms NormalDVR.exists_algHom_lift_tensor_fractionRing
