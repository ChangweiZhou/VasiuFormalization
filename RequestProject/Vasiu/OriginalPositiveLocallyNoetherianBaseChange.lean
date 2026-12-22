-- Global canonical BC over any LOCALLY
-- NOETHERIAN source, by its actual affine spectral open charts. This is not
-- noetherian approximation, and makes no assertion for arbitrary sources.
import RequestProject.Vasiu.OriginalPositiveCanonicalBaseChange
import Mathlib.AlgebraicGeometry.Noetherian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- The original positive identity-divisor canonical base-change morphism is
an isomorphism over a locally noetherian source and an arbitrary target. -/
theorem identityDivisor_positive_canonicalBaseChange_isIso_of_locallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) {T : Scheme.{u}} (g : T ⟶ S) :
    IsIso (pushforwardBaseChangeHom A.hom (pullback.snd A.hom g)
      (pullback.fst A.hom g) g pullback.condition (A.identityDivisorModule (n+1))) := by
  classical
  let D : S.affineOpens → Scheme.{u} := fun U => Spec Γ(S,U.1)
  let k : ∀ U : S.affineOpens, D U ⟶ S := fun U => U.2.fromSpec
  let C (U : S.affineOpens) := A.baseChange (k U)
  let a : ∀ U : S.affineOpens, (C U).carrier ⟶ A.carrier :=
    fun U => pullback.fst A.hom (k U)
  letI : ∀ U : S.affineOpens, IsOpenImmersion (k U) := fun U => by
    dsimp [k]
    infer_instance
  have H (U : S.affineOpens) : IsPullback (C U).hom (a U) (k U) A.hom :=
    (IsPullback.of_hasPullback A.hom (k U)).flip
  have hc : (⨆ U : S.affineOpens, (k U).opensRange) = ⊤ := by
    simpa only [k,IsAffineOpen.opensRange_fromSpec] using! (iSup_affineOpens_eq_top S)
  apply canonicalBaseChange_isIso_of_cartesian_open_cover A.hom
    (A.identityDivisorModule (n+1)) D (fun U => (C U).carrier) k
    (fun U => (C U).hom) a H hc _ g
  intro U B b
  letI : IsNoetherianRing Γ(S,U.1) := IsLocallyNoetherian.component_noetherian U
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (C U).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom (k U))
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom (k U) inferInstance
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso (k U) (n+1)
  exact (pushforwardBaseChangeHom_isIso_iff_of_moduleIso
    (C U).hom (pullback.snd (C U).hom b) (pullback.fst (C U).hom b) b
    pullback.condition J).mpr
      ((C U).identityDivisor_positive_canonicalBaseChange_isIso n b)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso_of_locallyNoetherian
