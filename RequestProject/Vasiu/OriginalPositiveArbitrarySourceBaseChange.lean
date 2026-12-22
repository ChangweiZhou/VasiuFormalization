import RequestProject.Vasiu.OriginalPositiveAffineBaseChange
import RequestProject.Vasiu.CanonicalBaseChangeSourceOpenImmersions

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Universal positive-divisor canonical base change for the ORIGINAL family
over an arbitrary scheme. The actual affine-source result is descended over
its spectral affine cover; neither source noetherianity nor target flatness
is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- The original positive identity-divisor canonical base-change morphism is
an isomorphism for arbitrary source and target schemes. -/
theorem identityDivisor_positive_canonicalBaseChange_isIso_arbitrarySource
    {S : Scheme.{u}}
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
      ((C U).identityDivisor_positive_canonicalBaseChange_isIso_affineOriginal n b)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso_arbitrarySource
