import RequestProject.Vasiu.CanonicalUniversalBaseChangeStability
import RequestProject.Vasiu.OriginalPositiveLocallyNoetherianBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal arbitrary base change of a noetherian-source abelian family
has universal positive-divisor canonical base change. The target base is
arbitrary; this is not yet transport across a pointed carrier isomorphism. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

theorem identityDivisor_positive_canonicalBaseChange_isIso_of_noetherian_model
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    {T : Scheme.{u}} (g : T ⟶ S) (n : ℕ)
    {B : Scheme.{u}} (b : B ⟶ T) :
    IsIso (pushforwardBaseChangeHom (A.baseChange g).hom
      (pullback.snd (A.baseChange g).hom b)
      (pullback.fst (A.baseChange g).hom b) b pullback.condition
      ((A.baseChange g).identityDivisorModule (n+1))) := by
  obtain ⟨J, hJ⟩ := A.exists_identityDivisor_pullback_iso g (n+1)
  apply (pushforwardBaseChangeHom_isIso_iff_of_moduleIso
    (A.baseChange g).hom (pullback.snd (A.baseChange g).hom b)
    (pullback.fst (A.baseChange g).hom b) b pullback.condition J).mp
  exact canonicalBaseChange_isIso_after_arbitrary_baseChange A.hom
    (A.identityDivisorModule (n+1))
    (fun b => A.identityDivisor_positive_canonicalBaseChange_isIso_of_locallyNoetherian n b)
    g b

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso_of_noetherian_model
