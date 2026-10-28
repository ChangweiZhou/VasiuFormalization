import RequestProject.Vasiu.ResidueExtensionStageClosedFibreConnected
import RequestProject.Vasiu.ResidueExtensionStageNativeFibreIso

/-! Each finite extension of the original local residue field gives a
connected actual field base change of the original proper flat LFP family,
provided one original fibre is geometrically connected. The localized
polynomial stage and its exact native closed-fibre comparison are produced. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem proper_local_finite_residueExtension_connected_of_geometric_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s))
    (L : Type u) [Field L] [Algebra B L]
    [Algebra (IsLocalRing.ResidueField B) L]
    [IsScalarTower B (IsLocalRing.ResidueField B) L]
    [Module.Finite (IsLocalRing.ResidueField B) L] :
    ConnectedSpace ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap B L))) : Scheme.{u}) := by
  obtain ⟨n, f, hf⟩ := residueExtension_polynomial_presentation B L
  letI : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom
  letI : ConnectedSpace
      ((pullback.snd p (Spec.map (CommRingCat.ofHom
        (algebraMap B (residueExtensionStage f))))).fiber
          (IsLocalRing.closedPoint (residueExtensionStage f))) :=
    residueExtensionStage_closedFibre_connected_of_geometric_good_fibre f p s hs
  let e := residueExtensionStage_nativeClosedFibreIso f hf p
  exact e.hom.surjective.connectedSpace e.hom.continuous

end VasiuICM
#print axioms VasiuICM.proper_local_finite_residueExtension_connected_of_geometric_good_fibre
