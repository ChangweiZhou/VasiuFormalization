import RequestProject.Conditional.Va3FlatGenericFibreDensity
import RequestProject.Foundations.SmoothOverDVRRegularStalks

/-!
# Va3 6.2.3's field `N` for the smooth test class, from the smooth-over-a-field input

`CURRENT_FRONTIER.md` (revision 5.25) records, as the single remaining hypothesis
of `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_regularStalks`,
the implication

> smooth over a discrete valuation ring ⇒ regular local rings.

`RequestProject/Foundations/SmoothOverDVRRegularStalks.lean` proves that
implication for *rings*.  This file transports it to *schemes* and thereby
discharges the hypothesis: for a smooth morphism `f : Y ⟶ Spec O` over the
arithmetic base `O` of [Va3, 3.2.3], every local ring of `Y` is regular, hence a
domain — the normality input of Va3 6.2.3's field `N`.

The only remaining input is the one pinned Mathlib does not provide:
`SmoothFieldFiberRegularStalksInput`, the regularity of the stalks of a smooth
algebra over a *field* (the closure ported in
`RequestProject/External/FLT/SmoothRegular/`).

## Contents (no `sorry`, no new axioms)

* `VasiuICM.ICMGeometry.isRegularLocalRing_stalk_of_smooth` — regularity of the
  local rings of a smooth `O`-scheme.
* `VasiuICM.ICMGeometry.isDomain_stalk_of_smooth` — hence they are domains.
* `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput`
  — **Va3 6.2.3's field `N` for the smooth test class**, with the
  smooth-over-a-field input as its only hypothesis.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM

namespace ICMGeometry

/-- **The local rings of a smooth scheme over the arithmetic base are regular.**

On an affine open `V ∋ y` the ring `Γ(Y, V)` is a smooth `O`-algebra
(`AlgebraicGeometry.HasRingHomProperty.appLE` for the `Smooth` morphism
property), and the stalk at `y` is its localization at the prime of `y`
(`AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`); so this is the ring-level
theorem `VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_dvr`
transported along that identification. -/
theorem isRegularLocalRing_stalk_of_smooth
    (hinput : SmoothFieldFiberRegularStalksInput.{0})
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{0}}
    (f : Y ⟶ baseScheme O) [Smooth f] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  haveI : IsAffine (baseScheme O) := inferInstanceAs (IsAffine (Spec (CommRingCat.of O)))
  obtain ⟨V, hVmem, hyV, -⟩ :=
    (Scheme.isBasis_affineOpens Y).exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  obtain ⟨V, hVaff, rfl⟩ := hVmem
  have hsm : RingHom.Smooth (f.appLE ⊤ V le_top).hom :=
    HasRingHomProperty.appLE (Q := RingHom.Smooth) @Smooth f inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V, hVaff⟩ le_top
  have hiso : RingHom.Smooth ((Scheme.ΓSpecIso (CommRingCat.of O)).inv).hom :=
    RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (CommRingCat.of O)).inv))
  letI : Algebra O Γ(Y, V) :=
    (((f.appLE ⊤ V le_top).hom).comp ((Scheme.ΓSpecIso (CommRingCat.of O)).inv).hom).toAlgebra
  haveI : Algebra.Smooth O Γ(Y, V) := RingHom.Smooth.comp hiso hsm
  letI : Algebra Γ(Y, V) (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y)) :=
    Y.presheaf.algebra_section_stalk ⟨y, hyV⟩
  haveI hloc := hVaff.isLocalization_stalk ⟨y, hyV⟩
  haveI : IsRegularLocalRing
      (Localization.AtPrime (hVaff.primeIdealOf ⟨y, hyV⟩).asIdeal) :=
    Foundations.isRegularLocalRing_localization_atPrime_of_smooth_dvr hinput O Γ(Y, V)
      (hVaff.primeIdealOf ⟨y, hyV⟩).asIdeal
  have hstalk : IsRegularLocalRing (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y)) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv (hVaff.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
        (Localization.AtPrime (hVaff.primeIdealOf ⟨y, hyV⟩).asIdeal)
        (Y.presheaf.stalk ((⟨y, hyV⟩ : V) : Y))).toRingEquiv
  exact hstalk

/-- **The local rings of a smooth scheme over the arithmetic base are domains**
([Va3, 3.2.1 2)] for the smooth test class): they are regular by
`isRegularLocalRing_stalk_of_smooth`, and a regular local ring is a domain. -/
theorem isDomain_stalk_of_smooth
    (hinput : SmoothFieldFiberRegularStalksInput.{0})
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{0}}
    (f : Y ⟶ baseScheme O) [Smooth f] (y : Y) :
    IsDomain (Y.presheaf.stalk y) :=
  haveI := isRegularLocalRing_stalk_of_smooth hinput f y
  IsRegularLocalRing.isDomain' _

/-- **Va3 6.2.3's field `N` for the smooth test class over an arithmetic discrete
valuation ring, with the smooth-over-a-field input as its only hypothesis.**

This strengthens
`VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks`
and `..._of_regularStalks`: the regularity/normality input for the test schemes,
which those theorems assumed, is now derived from smoothness over the arithmetic
base; the flatness/density input was already a theorem
(`denseRange_genericFibreProj_of_flat`).  What remains assumed is only the
regularity of the stalks of a smooth algebra over a *field*. -/
theorem normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput
    (hinput : SmoothFieldFiberRegularStalksInput.{0})
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) := by
  refine normalFlatGenericClopenExtension_smoothTestClass_of_domainStalks O ?_
  intro Y fY hfY y
  haveI : Smooth fY := hfY
  exact isDomain_stalk_of_smooth hinput fY y

end ICMGeometry

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.ICMGeometry.isRegularLocalRing_stalk_of_smooth
#print axioms VasiuICM.ICMGeometry.isDomain_stalk_of_smooth
#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput
