import RequestProject.Vasiu.GeometricallyConnectedImageFibre
import RequestProject.Vasiu.GeometricallyConnectedNativePredicate
import RequestProject.Vasiu.CoefficientSpecSchematicDominance

/-! An explicitly CONDITIONAL boundary receiver. Openness of the actual bad
geometric-fibre locus is the missing producer, not a consequence asserted here. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

def geometricConnectednessBadLocus {X S : Scheme.{u}} (f : X ⟶ S) : Set S :=
  {s | ¬ HasGeometricallyConnectedFibres (f.fiberToSpecResidueField s)}

theorem geometricallyConnectedFibres_of_dense_baseChange_of_open_badLocus
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hg : DenseRange g)
    (hf : HasGeometricallyConnectedFibres (pullback.snd f g))
    (hopen : IsOpen (geometricConnectednessBadLocus f)) :
    HasGeometricallyConnectedFibres f := by
  apply (hasGeometricallyConnectedFibres_iff_native f).mpr
  rw [geometrically_iff_forall_fiberToSpecResidueField]
  intro s
  apply (hasGeometricallyConnectedFibres_iff_native _).mp
  by_contra hbad
  have hne : (geometricConnectednessBadLocus f).Nonempty := ⟨s,hbad⟩
  obtain ⟨z,hz,⟨y,hy⟩⟩ := hg.inter_open_nonempty _ hopen hne
  exact hz (hy ▸ HasGeometricallyConnectedFibres.fibre_at_image f g hf y)

/-- Actual coefficient Spec density and the actual original fibre comparison
supply every premise except the explicitly retained openness obligation. -/
theorem coefficientModel_connectedFibres_of_open_badLocus
    {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
    (E : Subalgebra D R) (A : AbelianSchemeCore (Spec (.of R)))
    {X0 : Scheme.{u}} (p0 : X0 ⟶ Spec (.of E))
    (e : pullback p0 (Spec.map (CommRingCat.ofHom (algebraMap E R))) ≅ A.carrier)
    (he : e.inv ≫ pullback.snd _ _ = A.hom)
    (hopen : IsOpen (geometricConnectednessBadLocus p0)) :
    HasGeometricallyConnectedFibres p0 :=
  geometricallyConnectedFibres_of_dense_baseChange_of_open_badLocus p0 _
    (coefficientSpec_denseRange E) (A.coefficientModel_baseChange_connected_fibres p0 e he) hopen

end VasiuICM
#print axioms VasiuICM.geometricConnectednessBadLocus
#print axioms VasiuICM.geometricallyConnectedFibres_of_dense_baseChange_of_open_badLocus
#print axioms VasiuICM.coefficientModel_connectedFibres_of_open_badLocus
