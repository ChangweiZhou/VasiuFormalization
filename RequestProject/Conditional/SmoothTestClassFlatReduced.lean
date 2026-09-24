import RequestProject.Conditional.GenericDominanceUniqueness
import RequestProject.Verified.SmoothRegularStalksUnconditional

/-!
# The smooth test class is flat and reduced over a DVR

Audit item 9 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`:
`IsFlatReducedTestClass` (defined in
`RequestProject.Conditional.GenericDominanceUniqueness`) had no inhabitant, not even
for the smooth test class, so `hasExtensionProperty_of_exists` could never be applied
to `HealthyRegularTestClass.smoothTestClass`.

This file proves that inhabitant over a discrete valuation ring, the arithmetic base
of [Va3, 3.2.3].  The DVR hypothesis is sharp: over a nonreduced base, smooth does not
imply reduced (the identity of a nonreduced base is smooth).

* Flatness is Mathlib's `smooth → flat` instance.
* Reducedness reduces to an affine cover, reads smoothness off the ring map on global
  sections, and uses the project's unconditional regularity theorem
  `VasiuICM.Foundations.isRegularRing_of_smooth_dvr'` (a smooth algebra over a DVR is a
  regular ring) together with `isReduced_of_isRegularRing` below.

## Contents

* `isReduced_of_isRegularRing` — a regular ring is reduced.
* `isReduced_of_smooth_over_dvr` — a scheme smooth over a DVR is reduced.
* `smoothTestClass_isFlatReduced` — the `IsFlatReducedTestClass` inhabitant.
* `hasExtensionProperty_smoothTestClass_of_exists` — for separated models the
  smooth-class existence statement implies the smooth-class extension property.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace VasiuICM

/-- **A regular ring is reduced.**  Every localization at a prime ideal is a
regular local ring, hence a domain
(`IsRegularLocalRing.isDomain'`); a nilpotent element maps
to zero in each such localization, so its annihilator meets every prime
complement, forcing the annihilator to be the whole ring. -/
theorem isReduced_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A] :
    IsReduced A := by
  have hdom : ∀ (p : Ideal A) [p.IsPrime], IsDomain (Localization.AtPrime p) :=
    fun p hp => _root_.IsRegularLocalRing.isDomain' _
  refine ⟨fun x hx => ?_⟩
  by_contra hne
  haveI : Nontrivial A := ⟨x, 0, hne⟩
  -- The annihilator of `x`, as an ideal.
  let Ann : Ideal A :=
    { carrier := {r | r * x = 0}
      add_mem' := by
        intro a b ha hb
        show (a + b) * x = 0
        rw [add_mul, ha, hb, add_zero]
      zero_mem' := by show (0 : A) * x = 0; rw [zero_mul]
      smul_mem' := by
        intro c r hr
        show (c • r) * x = 0
        rw [smul_eq_mul, mul_assoc, hr, mul_zero] }
  have hmem : ∀ r : A, r ∈ Ann ↔ r * x = 0 := fun r => Iff.rfl
  have h1 : (1 : A) ∉ Ann := by
    rw [hmem]
    simp only [one_mul]
    exact hne
  have hAnn_ne : Ann ≠ ⊤ := by
    intro h
    rw [h] at h1
    exact h1 trivial
  obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal Ann hAnn_ne
  haveI := hm_max.isPrime
  -- `x` maps to `0` in the localization at `m`: it is nilpotent and the target
  -- is a domain.
  have himg : algebraMap A (Localization.AtPrime m) x =
      algebraMap A (Localization.AtPrime m) 0 := by
    haveI := hdom m
    obtain ⟨n, hn⟩ := hx.map (algebraMap A (Localization.AtPrime m))
    simp only [map_zero] at hn ⊢
    by_cases hn0 : n = 0
    · subst hn0
      simp only [pow_zero] at hn
      exact absurd hn one_ne_zero
    · rwa [pow_eq_zero_iff hn0] at hn
  -- Hence some `s ∉ m` kills `x`; but `s ∈ Ann ≤ m`, a contradiction.
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists m.primeCompl
    (Localization.AtPrime m)).mp himg
  have hsx : (c : A) * x = 0 := by
    have := hc
    rwa [mul_zero] at this
  exact c.2 (hle ((hmem c).mpr hsx))

/-- **A scheme smooth over a DVR is reduced.**  The DVR analogue of
`VasiuICM.SmoothReduced.isReduced_of_smooth_over_field`, proved via the
unconditional regularity theorem `isRegularRing_of_smooth_dvr'`. -/
theorem isReduced_of_smooth_over_dvr {O : Type u} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {X : Scheme.{u}} (f : X ⟶ ICMGeometry.baseScheme O)
    [Smooth f] : IsReduced X := by
  haveI : ∀ i, IsReduced (X.affineCover.X i) := by
    intro i
    have hsm : Smooth (X.affineCover.f i ≫ f) := inferInstance
    have hring : RingHom.Smooth ((X.affineCover.f i ≫ f).appTop).hom :=
      (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp hsm
    have hiso : RingHom.Smooth
        (((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ (X.affineCover.f i ≫ f).appTop).hom) := by
      exact (RingHom.Smooth.propertyIsLocal.respectsIso).2 _
        (Scheme.ΓSpecIso (CommRingCat.of O)).symm.commRingCatIsoToRingEquiv hring
    letI : Algebra O Γ(X.affineCover.X i, ⊤) :=
      (((Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫
        (X.affineCover.f i ≫ f).appTop).hom).toAlgebra
    haveI : Algebra.Smooth O Γ(X.affineCover.X i, ⊤) := hiso
    haveI : IsRegularRing Γ(X.affineCover.X i, ⊤) :=
      Foundations.isRegularRing_of_smooth_dvr' O _
    haveI : IsReduced Γ(X.affineCover.X i, ⊤) := isReduced_of_isRegularRing _
    exact isReduced_of_isAffine_isReduced _
  exact IsReduced.of_openCover _ X.affineCover

namespace ICMGeometry

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Audit item 9.**  The smooth test class over a discrete valuation ring
satisfies the flat+reduced test-class hypothesis, so
`GenericDominance.hasExtensionProperty_of_exists` applies to it. -/
theorem smoothTestClass_isFlatReduced :
    GenericDominance.IsFlatReducedTestClass (HealthyRegularTestClass.smoothTestClass O) where
  flat := fun fY h => by
    haveI : Smooth fY := h
    infer_instance
  reduced := fun fY h => by
    haveI : Smooth fY := h
    exact isReduced_of_smooth_over_dvr fY

/-- Over a DVR, for separated models the smooth-class *existence* statement implies
the smooth-class extension property: uniqueness is automatic. -/
theorem hasExtensionProperty_smoothTestClass_of_exists
    {M : Scheme.{u}} (f : M ⟶ baseScheme O) [IsSeparated f]
    (hex : GenericDominance.HasExtensionPropertyExistence
      (HealthyRegularTestClass.smoothTestClass O) f) :
    HasExtensionProperty (HealthyRegularTestClass.smoothTestClass O) f :=
  GenericDominance.hasExtensionProperty_of_exists smoothTestClass_isFlatReduced f hex

end ICMGeometry

end VasiuICM
