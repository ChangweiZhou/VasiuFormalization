import RequestProject.Vasiu.ResidueExtensionStage
import RequestProject.Vasiu.GeometricallyConnectedGoodFibreBaseChange
import RequestProject.Vasiu.ProperOriginalGeometricGoodFibre

/-! The actual residue-extension stage has preconnected closed fibre when
one original fibre is geometrically connected. The good point at the stage
is produced by faithful flatness; no ordinary-connectedness base-change
assumption and no henselian hypothesis are used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

local instance residueStage_preconnected_kernel_prime
    {B L : Type u} [CommRing B] [Field L] [Algebra B L]
    {n : ℕ} (f : MvPolynomial (Fin n) B →ₐ[B] L) :
    (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom

theorem residueExtensionStage_closedFibre_preconnected_of_geometric_good_fibre
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {L : Type u} [Field L] [Algebra B L]
    [Algebra (IsLocalRing.ResidueField B) L]
    [IsScalarTower B (IsLocalRing.ResidueField B) L]
    {n : ℕ} (f : MvPolynomial (Fin n) B →ₐ[B] L)
    {X : Scheme.{u}} (p : X ⟶ Spec (.of B))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B))
    (hs : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s)) :
    PreconnectedSpace
      ((pullback.snd p (Spec.map (CommRingCat.ofHom
        (algebraMap B (residueExtensionStage f))))).fiber
          (IsLocalRing.closedPoint (residueExtensionStage f))) := by
  letI := residueExtensionStage_noetherian f
  letI := residueExtensionStage_faithfullyFlat f
  obtain ⟨t, ht, hg⟩ := faithfullyFlat_exists_geometricallyConnected_fibre_above
    (C := residueExtensionStage f) p s hs
  exact proper_original_closedFibre_preconnected_of_geometric_good_fibre
    (pullback.snd p (Spec.map (CommRingCat.ofHom
      (algebraMap B (residueExtensionStage f))))) t hg

end VasiuICM
#print axioms VasiuICM.residueExtensionStage_closedFibre_preconnected_of_geometric_good_fibre
