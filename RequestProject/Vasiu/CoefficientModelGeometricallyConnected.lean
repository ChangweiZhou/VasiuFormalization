import RequestProject.Vasiu.ProperAffineGeometricSpecialization
import RequestProject.Vasiu.CoefficientSpecMinimalPrimeLift
import RequestProject.Vasiu.GeometricallyConnectedImageFibre
import RequestProject.Vasiu.GeometricallyConnectedNativePredicate

/-! Unconditional geometric connectedness for the actual proper flat finitely
presented coefficient model. Minimal-prime image points and genuine geometric
specialization replace the old open-bad-locus premise. No surjectivity or
flatness of the coefficient inclusion is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem coefficientStage_geometricallyConnectedFibres
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) [IsNoetherianRing E]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of E))
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hgood : HasGeometricallyConnectedFibres
      (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap E R))))) :
    HasGeometricallyConnectedFibres p := by
  apply (hasGeometricallyConnectedFibres_iff_native p).mpr
  rw [geometrically_iff_forall_fiberToSpecResidueField]
  intro s
  apply (hasGeometricallyConnectedFibres_iff_native _).mp
  obtain ⟨q,hqs⟩ := coefficientSpec_exists_specializing_image E s
  exact proper_affine_geometricallyConnected_fibre_of_specializes p s
    ((Spec.map (CommRingCat.ofHom (algebraMap E R))) q) hqs
    (HasGeometricallyConnectedFibres.fibre_at_image p _ hgood q)

theorem coefficientModel_connectedFibres
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) [IsNoetherianRing E]
    (A : AbelianSchemeCore (Spec (.of R)))
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of E))
    [IsProper p0] [Flat p0] [LocallyOfFinitePresentation p0]
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom) :
    HasGeometricallyConnectedFibres p0 :=
  coefficientStage_geometricallyConnectedFibres E p0
    (A.coefficientModel_baseChange_connected_fibres p0 e he)

end VasiuICM
#print axioms VasiuICM.coefficientStage_geometricallyConnectedFibres
#print axioms VasiuICM.coefficientModel_connectedFibres
