import RequestProject.Vasiu.SmoothCurveStalkValuation
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

/-! Source-only: affine section rings of the ORIGINAL integral smooth curve
are integrally closed, via actual stalks and actual affine localizations. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.RationalExtension

theorem integrallyClosed_stalk_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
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
  letI : Algebra.IsStandardSmooth Γ(Spec (.of K), ⊤) Γ(X, V) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  letI : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    (X.presheaf.germ V x hx).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hV.isLocalization_stalk ⟨x, hx⟩
  exact (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    Γ(Spec (.of K), ⊤) Γ(X, V) (hV.primeIdealOf ⟨x, hx⟩).asIdeal
      (X.presheaf.stalk x)).2

/-- No normality or Dedekind premise: normality is produced from the original
smooth curve and transported through the native affine stalk localization. -/
theorem integrallyClosed_affineSections_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    (W : X.Opens) (hW : IsAffineOpen W) [Nonempty W] :
    IsIntegrallyClosed Γ(X, W) := by
  classical
  apply IsIntegrallyClosed.of_localization_maximal
  intro p hp hpmax
  let q : PrimeSpectrum Γ(X, W) := ⟨p, inferInstance⟩
  have hx : hW.fromSpec q ∈ W := by
    change hW.fromSpec q ∈ (W : Set X)
    rw [← hW.range_fromSpec]
    exact Set.mem_range_self q
  letI : Algebra Γ(X, W) (X.presheaf.stalk (hW.fromSpec q)) :=
    (X.presheaf.germ W (hW.fromSpec q) hx).hom.toAlgebra
  letI := hW.isLocalization_stalk' q hx
  letI := integrallyClosed_stalk_of_smoothCurve K f (hW.fromSpec q)
  exact IsIntegrallyClosed.of_equiv
    (IsLocalization.algEquiv p.primeCompl
      (X.presheaf.stalk (hW.fromSpec q)) (Localization.AtPrime p)).toRingEquiv

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.integrallyClosed_stalk_of_smoothCurve
#print axioms VasiuICM.RationalExtension.integrallyClosed_affineSections_of_smoothCurve
