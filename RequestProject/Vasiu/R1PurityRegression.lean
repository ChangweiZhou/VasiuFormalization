import RequestProject.Conditional.ActualCompletedLocalTheorem

/-!
# R1 purity/ramification regression

This is the required negative witness for the purity gate: odd horizontal
quadratic multiplicity forces failure of étaleness away from the vertical
uniformizer.  The witness is stated on actual rings and the actual quadratic
generic-fibre data; no global Shimura-model conclusion is inferred from it.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

universe u

theorem odd_quadratic_multiplicity_is_not_etale_away
    {R E : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing E] [IsDomain E] [Algebra R E] [FaithfulSMul R E]
    (L : ActualHeightOneQuadraticLocalizationInput R E)
    (Q : QuadraticGenericFiberData (R := R) (E := E)) (π q : R)
    (hq : Prime q) (horiz : ¬ Associated q π)
    (hodd : ¬ Even (multiplicity q Q.integralRepresentative)) :
    ¬ EtaleAwayFromUniformizer R E π :=
  quadratic_oddMultiplicity_not_etaleAway L Q π q hq horiz hodd

end VasiuICM.Conditional
