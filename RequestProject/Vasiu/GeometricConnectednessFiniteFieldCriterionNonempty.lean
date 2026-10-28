import RequestProject.Vasiu.GeometricConnectednessFiniteFieldCriterion
import RequestProject.Vasiu.FieldBaseChangeNonempty

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem geometricallyConnectedFibres_of_finite_field_tests_of_nonempty
    {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) [QuasiCompact p] [IsSeparated p]
    (hfinite : ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L],
      ConnectedSpace ↥(pullback p
        (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u})) :
    HasGeometricallyConnectedFibres p :=
  geometricallyConnectedFibres_of_finite_field_tests p
    (fun K _ t => field_baseChange_nonempty p t) hfinite

end VasiuICM
#print axioms VasiuICM.geometricallyConnectedFibres_of_finite_field_tests_of_nonempty
