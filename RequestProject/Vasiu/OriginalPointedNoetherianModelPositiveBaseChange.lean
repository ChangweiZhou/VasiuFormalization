import RequestProject.Vasiu.OriginalNoetherianModelPositiveBaseChange
import RequestProject.Vasiu.CanonicalUniversalCartesianBaseChange
import RequestProject.Vasiu.PointedIsoIdentityDivisorComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual positive-divisor canonical base change for any original family
pointedly isomorphic to an arbitrary base change of a noetherian model.
No group-law transport, source flatness, or chosen cohomology isomorphism is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

theorem identityDivisor_positive_canonicalBaseChange_isIso_of_pointed_noetherian_model
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A0 : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A0.hom]
    {T : Scheme.{u}} (g : T ⟶ S)
    (A : AbelianSchemeCore T) [SmoothOfRelativeDimension 1 A.hom]
    (e : A.carrier ≅ (A0.baseChange g).carrier)
    (hover : e.hom ≫ (A0.baseChange g).hom = A.hom)
    (hpoint : A.one ≫ e.hom = (A0.baseChange g).one)
    (n : ℕ) {B : Scheme.{u}} (b : B ⟶ T) :
    IsIso (pushforwardBaseChangeHom A.hom (pullback.snd A.hom b)
      (pullback.fst A.hom b) b pullback.condition
      (A.identityDivisorModule (n+1))) := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A0.baseChange g).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A0.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A0.hom g inferInstance
  obtain ⟨J,hJ⟩ := (A0.baseChange g).exists_identityDivisor_pointedIso_pullback_iso A e hpoint (n+1)
  exact canonicalBaseChange_isIso_of_over_base_iso (A0.baseChange g).hom A.hom e hover
    ((A0.baseChange g).identityDivisorModule (n+1)) (A.identityDivisorModule (n+1)) J
    (fun b => A0.identityDivisor_positive_canonicalBaseChange_isIso_of_noetherian_model g n b) b

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso_of_pointed_noetherian_model
