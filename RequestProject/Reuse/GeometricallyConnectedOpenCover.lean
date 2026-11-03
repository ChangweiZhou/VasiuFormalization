import RequestProject.Vasiu.GeometricallyConnectedNativePredicate
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem connectedSpace_closedUnderSchemeIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (fun Y : Scheme.{u} => ConnectedSpace Y) where
  of_iso e h := by
    letI := h
    exact e.hom.surjective.connectedSpace e.hom.continuous

namespace HasGeometricallyConnectedFibres
 theorem of_actualOpenCover {X S : Scheme.{u}} (f : X ⟶ S) (U : S.OpenCover)
    (h : ∀ a, HasGeometricallyConnectedFibres (U.pullbackHom f a)) :
    HasGeometricallyConnectedFibres f := by
  letI := connectedSpace_closedUnderSchemeIsomorphisms
  apply (hasGeometricallyConnectedFibres_iff_native f).mpr
  apply IsZariskiLocalAtTarget.of_openCover
    (P := geometrically (fun Y : Scheme.{u} => ConnectedSpace Y)) U
  intro a
  exact (hasGeometricallyConnectedFibres_iff_native _).mp (h a)
end HasGeometricallyConnectedFibres
end VasiuICM
