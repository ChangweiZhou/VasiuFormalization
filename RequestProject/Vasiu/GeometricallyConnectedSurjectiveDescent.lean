import RequestProject.Vasiu.GeometricallyConnectedCarrierComparison
import Mathlib.AlgebraicGeometry.ResidueField

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.HasGeometricallyConnectedFibres

/-- Connectedness descends along a genuinely surjective base change. A
residue field of the actual base-change point supplies the common field;
no independently chosen fibre comparison or algebraically closed lift is assumed. -/
theorem of_surjective_baseChange
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) [Surjective g]
    (hf : HasGeometricallyConnectedFibres (pullback.snd f g)) :
    HasGeometricallyConnectedFibres f := by
  intro L _ _ t
  obtain ⟨z,_⟩ := (pullback.snd g t).surjective (IsLocalRing.closedPoint L)
  let Z : Scheme.{u} := pullback g t
  let K := Z.residueField z
  let a : Spec K ⟶ T := Z.fromSpecResidueField z ≫ pullback.fst g t
  let b : Spec K ⟶ Spec (.of L) := Z.fromSpecResidueField z ≫ pullback.snd g t
  have hab : a ≫ g = b ≫ t := by
    dsimp only [a,b]
    rw [Category.assoc,Category.assoc,pullback.condition]
  letI : ConnectedSpace ((pullback (pullback.snd f g) a : Scheme.{u}) : Type u) :=
    hf.connectedSpace_pullback_field K a
  let ea := pullbackLeftPullbackSndIso f g a
  have hca : ConnectedSpace ((pullback f (a ≫ g) : Scheme.{u}) : Type u) :=
    ea.hom.surjective.connectedSpace ea.hom.continuous
  have hcb : ConnectedSpace ((pullback f (b ≫ t) : Scheme.{u}) : Type u) := by
    rwa [← hab]
  letI := hcb
  let eb := pullbackLeftPullbackSndIso f t b
  letI : ConnectedSpace ((pullback (pullback.snd f t) b : Scheme.{u}) : Type u) :=
    eb.inv.surjective.connectedSpace eb.inv.continuous
  letI : Surjective b := ⟨Function.surjective_to_subsingleton b⟩
  exact (pullback.fst (pullback.snd f t) b).surjective.connectedSpace
    (pullback.fst (pullback.snd f t) b).continuous

end VasiuICM.HasGeometricallyConnectedFibres
#print axioms VasiuICM.HasGeometricallyConnectedFibres.of_surjective_baseChange
