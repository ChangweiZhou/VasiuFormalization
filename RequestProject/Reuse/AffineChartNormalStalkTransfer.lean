import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Canonical actual-stalk comparison for an affine open chart. This transfers
pointwise ring properties only; it does not assert locally Noetherian geometry
or a Noetherian coordinate ring for the chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
universe u
variable {Y : Scheme.{u}} (A : CommRingCat.{u})
variable (j : Spec A ⟶ Y) [IsOpenImmersion j]

def affineChartStalkLocalizationEquiv (x : PrimeSpectrum A) :
    Y.presheaf.stalk (j x) ≃+* Localization.AtPrime x.asIdeal :=
  ((asIso (j.stalkMap x)) ≪≫ Spec.stalkIso A x).commRingCatIsoToRingEquiv

include j in
theorem affineChart_localization_domain
    (h : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (x : PrimeSpectrum A) :
    IsDomain (Localization.AtPrime x.asIdeal) := by
  letI := h (j x)
  exact MulEquiv.isDomain (Y.presheaf.stalk (j x))
    (affineChartStalkLocalizationEquiv A j x).symm.toMulEquiv

include j in
theorem affineChart_localization_noetherian
    (h : ∀ y : Y, IsNoetherianRing (Y.presheaf.stalk y)) (x : PrimeSpectrum A) :
    IsNoetherianRing (Localization.AtPrime x.asIdeal) := by
  letI := h (j x)
  exact isNoetherianRing_of_ringEquiv _ (affineChartStalkLocalizationEquiv A j x)

include j in
theorem affineChart_localization_integrallyClosed
    (h : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) (x : PrimeSpectrum A) :
    IsIntegrallyClosed (Localization.AtPrime x.asIdeal) := by
  letI := h (j x)
  exact IsIntegrallyClosed.of_equiv (affineChartStalkLocalizationEquiv A j x)

/-- Domain stalks imply reducedness of the actual scheme, without neighborhood
Noetherianness. This is the hypothesis used by dense-open morphism uniqueness. -/
theorem scheme_reduced_of_domain_stalks
    (h : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) : IsReduced Y := by
  letI (y : Y) : IsDomain (Y.presheaf.stalk y) := h y
  exact isReduced_of_isReduced_stalk Y

end VasiuICM
#print axioms VasiuICM.affineChartStalkLocalizationEquiv
#print axioms VasiuICM.affineChart_localization_domain
#print axioms VasiuICM.affineChart_localization_noetherian
#print axioms VasiuICM.affineChart_localization_integrallyClosed
#print axioms VasiuICM.scheme_reduced_of_domain_stalks
