import RequestProject.Vasiu.FiniteComponentProjectiveChowCover
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Base change of the ORIGINAL finite proper cover. Sources are the literal
structural pullbacks; no Chow construction or noetherianity over the new base. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S)
variable {Y : Scheme.{u}} (π : Y ⟶ X)

def structuralFamilyBaseChangeMap : pullback (π ≫ p) g ⟶ pullback p g :=
  (pullbackRightPullbackFstIso p g π).inv ≫
    pullback.snd π (pullback.fst p g)

@[reassoc] theorem structuralFamilyBaseChangeMap_fst :
    structuralFamilyBaseChangeMap p g π ≫ pullback.fst p g =
      pullback.fst (π ≫ p) g ≫ π := by
  simp [structuralFamilyBaseChangeMap]

@[reassoc] theorem structuralFamilyBaseChangeMap_snd :
    structuralFamilyBaseChangeMap p g π ≫ pullback.snd p g =
      pullback.snd (π ≫ p) g := by
  simp [structuralFamilyBaseChangeMap]

instance structuralFamilyBaseChangeMap_proper [IsProper π] :
    IsProper (structuralFamilyBaseChangeMap p g π) := by
  dsimp only [structuralFamilyBaseChangeMap]
  infer_instance

instance structuralFamilyBaseChangeMap_closedImmersion [IsClosedImmersion π] :
    IsClosedImmersion (structuralFamilyBaseChangeMap p g π) := by
  dsimp only [structuralFamilyBaseChangeMap]
  infer_instance

theorem structuralFamilyBaseChange_jointlySurjective
    {ι : Type v} (Y : ι → Scheme.{u}) (π : ∀ i, Y i ⟶ X)
    (hcover : ∀ x : X, ∃ i, ∃ y : Y i, π i y = x) :
    ∀ x : ↥(pullback p g), ∃ i, ∃ y : ↥(pullback (π i ≫ p) g),
      structuralFamilyBaseChangeMap p g (π i) y = x := by
  intro x
  obtain ⟨i,y,hy⟩ := hcover (pullback.fst p g x)
  obtain ⟨z,hz₁,hz₂⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (π i) (pullback.fst p g)) y x hy
  let E := pullbackRightPullbackFstIso p g (π i)
  refine ⟨i,E.hom z,?_⟩
  change pullback.snd (π i) (pullback.fst p g) (E.inv (E.hom z)) = x
  have he : E.inv (E.hom z) = z := by
    have h := congrArg (fun f => f z) E.hom_inv_id
    exact h
  rw [he]
  exact hz₂
end VasiuICM
#print axioms VasiuICM.structuralFamilyBaseChangeMap_fst
#print axioms VasiuICM.structuralFamilyBaseChangeMap_snd
#print axioms VasiuICM.structuralFamilyBaseChangeMap_proper
#print axioms VasiuICM.structuralFamilyBaseChangeMap_closedImmersion
#print axioms VasiuICM.structuralFamilyBaseChange_jointlySurjective
