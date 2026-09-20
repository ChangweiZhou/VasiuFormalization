import RequestProject.Foundations.StandardSmoothRegular
import RequestProject.Conditional.Va3SmoothStalksRegular

/-!
# Regular stalks of smooth schemes, unconditionally

`CURRENT_FRONTIER.md` (revision 5.26) left exactly one hypothesis in Va3 6.2.3's field `N` for
the smooth test class: `SmoothFieldFiberRegularStalksInput`, the regularity of the localizations
of a smooth algebra over a *field*.  That input is now a theorem
(`VasiuICM.Foundations.smoothFieldFiberRegularStalksInput`, proved through the Jacobian
criterion), so every statement of the previous round that carried it as a hypothesis becomes
unconditional.  This file records those unconditional forms.

## Contents (no `sorry`, no new axioms)

* `VasiuICM.Foundations.isRegularLocalRing_localization_atPrime_of_smooth_dvr'` — every
  localization at a prime of a smooth algebra over a discrete valuation ring is regular.
* `VasiuICM.Foundations.isRegularRing_of_smooth_dvr'` — the global ring form.
* `VasiuICM.ICMGeometry.isRegularLocalRing_stalk_of_smooth'` — the local rings of a smooth
  scheme over the arithmetic base of [Va3, 3.2.3] are regular.
* `VasiuICM.ICMGeometry.isDomain_stalk_of_smooth'` — hence they are domains ([Va3, 3.2.1 2)]).
* `VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional` —
  **Va3 6.2.3's field `N` for the smooth test class, with no remaining hypothesis.**
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

universe u

open CategoryTheory AlgebraicGeometry

namespace VasiuICM

namespace Foundations

/-- **Smooth over a discrete valuation ring ⇒ regular local rings**, unconditionally: the
smooth-over-a-field input of the previous round is now the theorem
`smoothFieldFiberRegularStalksInput`. -/
theorem isRegularLocalRing_localization_atPrime_of_smooth_dvr'
    (O A : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A]
    (p : Ideal A) [p.IsPrime] :
    _root_.IsRegularLocalRing (Localization.AtPrime p) :=
  isRegularLocalRing_localization_atPrime_of_smooth_dvr smoothFieldFiberRegularStalksInput O A p

/-- **A smooth algebra over a discrete valuation ring is a regular ring**, unconditionally. -/
theorem isRegularRing_of_smooth_dvr'
    (O A : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing A] [Algebra O A] [Algebra.Smooth O A] :
    IsRegularRing A :=
  isRegularRing_of_smooth_dvr smoothFieldFiberRegularStalksInput O A

end Foundations

namespace ICMGeometry

/-- **The local rings of a smooth scheme over the arithmetic base are regular**, with no
remaining hypothesis. -/
theorem isRegularLocalRing_stalk_of_smooth'
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{0}}
    (f : Y ⟶ baseScheme O) [Smooth f] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) :=
  isRegularLocalRing_stalk_of_smooth Foundations.smoothFieldFiberRegularStalksInput f y

/-- **The local rings of a smooth scheme over the arithmetic base are domains**
([Va3, 3.2.1 2)]), with no remaining hypothesis. -/
theorem isDomain_stalk_of_smooth'
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Y : Scheme.{0}}
    (f : Y ⟶ baseScheme O) [Smooth f] (y : Y) :
    IsDomain (Y.presheaf.stalk y) :=
  isDomain_stalk_of_smooth Foundations.smoothFieldFiberRegularStalksInput f y

/-- **Va3 6.2.3's field `N` for the smooth test class over an arithmetic discrete valuation
ring, unconditionally.**  All three inputs of the previous rounds — the open generic point, the
normality (domain stalks) and the density of the generic fibre — are theorems, and the
smooth-over-a-field regularity input is now proved as well. -/
theorem normalFlatGenericClopenExtension_smoothTestClass_unconditional
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    NormalFlatGenericClopenExtensionTheorem (HealthyRegularTestClass.smoothTestClass O) :=
  normalFlatGenericClopenExtension_smoothTestClass_of_smoothFieldInput
    Foundations.smoothFieldFiberRegularStalksInput O

end ICMGeometry

end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.Foundations.smoothFieldFiberRegularStalksInput
#print axioms VasiuICM.Foundations.isRegularRing_of_smooth_dvr'
#print axioms VasiuICM.ICMGeometry.isRegularLocalRing_stalk_of_smooth'
#print axioms VasiuICM.ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional
