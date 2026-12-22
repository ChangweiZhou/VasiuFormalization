import RequestProject.Vasiu.LocalizedOriginalModuleBaseChange
import RequestProject.Vasiu.CanonicalBaseChangeSourceOpenImmersions

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Global canonical base change for the ORIGINAL
positive identity divisor over a noetherian affine spectrum. The target is
arbitrary and every local input comes from the checked geometric producers. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- The actual adjunction-mate base-change morphism is an isomorphism.
No flatness, noetherianity, reducedness or perfectness of the target is assumed. -/
theorem identityDivisor_positive_canonicalBaseChange_isIso
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (n : ℕ) {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) :
    IsIso (pushforwardBaseChangeHom A.hom (pullback.snd A.hom g)
      (pullback.fst A.hom g) g pullback.condition (A.identityDivisorModule (n+1))) := by
  classical
  choose V hV W hW hdata using
    (fun s : Spec (.of R) => A.exists_localized_originalModule_canonicalBaseChange_isIso s n)
  let D : Spec (.of R) → Scheme.{u} := fun s => (W s).1.toScheme
  let C (s : Spec (.of R)) := (A.baseChange (V s).1.ι).baseChange (W s).1.ι
  let k : ∀ s, D s ⟶ Spec (.of R) := fun s => (W s).1.ι ≫ (V s).1.ι
  let a : ∀ s, (C s).carrier ⟶ A.carrier := fun s =>
    pullback.fst (A.baseChange (V s).1.ι).hom (W s).1.ι ≫ pullback.fst A.hom (V s).1.ι
  letI : ∀ s, IsOpenImmersion (k s) := fun s => by dsimp [k]; infer_instance
  have H (s : Spec (.of R)) : IsPullback (C s).hom (a s) (k s) A.hom := (hdata s).1
  have hc : (⨆ s : Spec (.of R), (k s).opensRange) = ⊤ := by
    apply top_unique
    intro s _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨s,?_⟩
    change s ∈ Set.range (k s).base
    exact ⟨(⟨⟨s,hV s⟩,hW s⟩ : (W s).1.toScheme),rfl⟩
  exact canonicalBaseChange_isIso_of_cartesian_open_cover A.hom
    (A.identityDivisorModule (n+1)) D (fun s => (C s).carrier) k
    (fun s => (C s).hom) a H hc (fun s {B} b => (hdata s).2 B b) g

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_positive_canonicalBaseChange_isIso
