import RequestProject.Vasiu.OriginalPositiveDivisorFieldDimension
import RequestProject.Vasiu.AbelianSchemeBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ResidueField

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The positive-divisor rank theorem on the literal base-changed abelian
curve at an actual field point. This does not identify a fibre of a
pushforward with these sections and does not assert relative base change. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem fieldFibre_identityDivisor_positive_finrank
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) (n : ℕ) :
    finrank Γ(Spec (.of K),⊤)
      Γ((Scheme.Modules.pushforward (A.baseChange g).hom).obj
        ((A.baseChange g).identityDivisorModule (n+1)),⊤) = n+1 := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange g).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom g inferInstance
  exact (A.baseChange g).identityDivisor_field_positive_finrank n

theorem residueFibre_identityDivisor_positive_finrank (s : S) (n : ℕ) :
    finrank Γ(Spec (.of (S.residueField s)),⊤)
      Γ((Scheme.Modules.pushforward (A.baseChange (S.fromSpecResidueField s)).hom).obj
        ((A.baseChange (S.fromSpecResidueField s)).identityDivisorModule (n+1)),⊤) = n+1 :=
  A.fieldFibre_identityDivisor_positive_finrank (S.fromSpecResidueField s) n

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_identityDivisor_positive_finrank
#print axioms VasiuICM.AbelianSchemeCore.residueFibre_identityDivisor_positive_finrank
