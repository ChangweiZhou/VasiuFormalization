import RequestProject.Vasiu.FiniteProjectiveLocalCompletionClopenEffectivity
import RequestProject.Vasiu.FiniteProperClosedFibreClopenEffectivity
import RequestProject.Vasiu.StructuralFiniteCoverBaseChange

/-! Clopen effectivity over the actual local completion point for every
original proper scheme over a noetherian local ring. Chow covers are produced
ONLY over the original noetherian ring and then basechanged. No noetherianity
or henselianity of the local completion point ring is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem properLocalCompletionPoint_closedFibre_clopen_effectivity
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B)) [IsProper p] :
    HasClosedFibreClopenEffectivity
      (pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))) := by
  obtain ⟨ι,hι,Y,π,hcover,hdata⟩ :=
    proper_exists_finite_jointlySurjective_projective_chow_family p
  letI : Fintype ι := hι
  letI : ∀ i, IsProper (π i) := fun i => (hdata i).1
  let g := localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)
  let Y' (i : ι) := pullback (π i ≫ p) g
  let π' (i : ι) := structuralFamilyBaseChangeMap p g (π i)
  letI : ∀ i, IsProper (π' i) := fun i => by
    dsimp only [π']
    infer_instance
  apply finiteProper_closedFibre_clopen_effectivity (pullback.snd p g) Y' π'
    (structuralFamilyBaseChange_jointlySurjective p g Y π hcover)
  intro i
  change HasClosedFibreClopenEffectivity
    (structuralFamilyBaseChangeMap p g (π i) ≫ pullback.snd p g)
  rw [structuralFamilyBaseChangeMap_snd]
  obtain ⟨κ,hκ,hκne,c,hc,hstructure⟩ := (hdata i).2
  letI : Fintype κ := hκ
  letI : Nonempty κ := hκne
  letI : IsClosedImmersion c := hc
  exact finiteIndexProjectiveLocalCompletedBase_closedFibre_clopen_effectivity
    (π i ≫ p) c hstructure
end VasiuICM
#print axioms VasiuICM.properLocalCompletionPoint_closedFibre_clopen_effectivity
