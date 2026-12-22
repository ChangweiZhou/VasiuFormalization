import RequestProject.Vasiu.GeometricallyConnectedBaseChange
import RequestProject.Vasiu.AbelianSchemeFieldConnected

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.HasGeometricallyConnectedFibres

theorem of_carrier_iso
    {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : HasGeometricallyConnectedFibres f) (e : Y ≅ X)
    (he : e.inv ≫ g = f) : HasGeometricallyConnectedFibres g := by
  intro K _ _ t
  letI : ConnectedSpace ((pullback f t : Scheme.{u}) : Type u) := hf K t
  let m : pullback f t ⟶ pullback g t :=
    pullback.map f t g t e.inv (𝟙 _) (𝟙 _)
      (by simpa using! he.symm) (by simp)
  letI : IsIso m := by dsimp [m]; infer_instance
  exact m.surjective.connectedSpace m.continuous

/-- The algebraically closed fibre predicate also gives connectedness over
EVERY field point by actual algebraic-closure base change and surjectivity. -/
theorem connectedSpace_pullback_field
    {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : HasGeometricallyConnectedFibres f)
    (K : Type u) [Field K] (t : Spec (.of K) ⟶ S) :
    ConnectedSpace ((pullback f t : Scheme.{u}) : Type u) :=
  (hf.pullback_snd t).connectedSpace_of_field

end VasiuICM.HasGeometricallyConnectedFibres
namespace VasiuICM.AbelianSchemeCore
variable {R D : Type u} [CommRing R] [CommRing D] [Algebra D R]
  (A : AbelianSchemeCore (Spec (.of R)))

/-- Geometric connectedness for the literal scalar extension of a produced
coefficient model, using its actual original-carrier comparison. -/
theorem coefficientModel_baseChange_connected_fibres
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of D))
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    HasGeometricallyConnectedFibres
      (pullback.snd p0 (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
  A.connected_fibres.of_carrier_iso e he

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.HasGeometricallyConnectedFibres.of_carrier_iso
#print axioms VasiuICM.HasGeometricallyConnectedFibres.connectedSpace_pullback_field
#print axioms VasiuICM.AbelianSchemeCore.coefficientModel_baseChange_connected_fibres
