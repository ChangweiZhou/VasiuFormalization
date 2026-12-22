import RequestProject.Vasiu.StandardSmoothCurveValuation
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties

/-! Rebuilt actual smooth-curve stalk domain and valuation producer; no integral-scheme premise. -/
namespace VasiuICM.RationalExtension
universe u
open CategoryTheory AlgebraicGeometry

theorem domain_valuationRing_stalk_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ hdom : IsDomain (X.presheaf.stalk x),
      @ValuationRing (X.presheaf.stalk x) _ hdom := by
  classical
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 1) (f := f) x
  have hUtop : U = ⊤ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      have hfx : f x ∈ U := e hx
      simpa only [Subsingleton.elim y (f x)] using! hfx
  subst U
  letI : Field Γ(Spec (.of K), ⊤) :=
    (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  letI : Algebra Γ(Spec (.of K), ⊤) Γ(X, V) := (f.appLE ⊤ V e).hom.toAlgebra
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1
      Γ(Spec (.of K), ⊤) Γ(X, V) := hf.toAlgebra
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    (X.presheaf.germ V x hx).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hV.isLocalization_stalk ⟨x, hx⟩
  exact valuationRing_of_standardSmoothCurve_localization
    Γ(Spec (.of K), ⊤) Γ(X, V) (hV.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.domain_valuationRing_stalk_of_smoothCurve
