import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Connectedness and integrality for actual global sections

The canonical map to the spectrum of global sections has dense image for
a quasi-compact scheme. Thus connectedness of the original scheme supplies
connectedness of its affine global-section spectrum. Properness separately
supplies the integral scalar map. These facts do not assume that the source
scheme is integral.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

/-- A compact connected scheme has a preconnected spectrum of global sections. -/
theorem globalSections_preconnectedSpectrum (X : Scheme.{u})
    [CompactSpace X] [PreconnectedSpace X] :
    PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
  X.toSpecΓ.denseRange.preconnectedSpace X.toSpecΓ.continuous

/-- The actual scalar map on global sections is integral for a universally
closed scheme over a field, without an integrality hypothesis on the source. -/
theorem globalSections_scalarMap_integral (K : Type u) [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f] :
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom.IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2
    (e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

end VasiuICM

#print axioms VasiuICM.globalSections_preconnectedSpectrum
#print axioms VasiuICM.globalSections_scalarMap_integral
