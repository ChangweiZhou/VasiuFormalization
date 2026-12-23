import RequestProject.Vasiu.LocalizationSpecializingPoint
import RequestProject.Vasiu.ProperLocalClosedFibreGeometricallyConnected
import RequestProject.Vasiu.GeometricallyConnectedGoodFibreBaseChange
import RequestProject.Vasiu.GeometricallyConnectedFibreImageDescent
import Mathlib.RingTheory.Localization.Submodule

/-! Geometric connectedness specializes in an actual proper flat locally
finitely presented family over a noetherian affine base. The point is localized
canonically, and its closed point maps back to the original point exactly. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM

theorem localizationAtPointSpecMap_closedPoint
    (B : Type u) [CommRing B] (s : Spec (.of B)) :
    localizationAtPointSpecMap B s
      (IsLocalRing.closedPoint (Localization.AtPrime s.asIdeal)) = s := by
  apply PrimeSpectrum.ext
  exact IsLocalization.AtPrime.under_maximalIdeal
    (Localization.AtPrime s.asIdeal) s.asIdeal

theorem proper_affine_geometricallyConnected_fibre_of_localization_good_fibre
    {B : Type u} [CommRing B] [IsNoetherianRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s : Spec (.of B)) (z : Spec (.of (Localization.AtPrime s.asIdeal)))
    (hzgood : HasGeometricallyConnectedFibres
      ((pullback.snd p (localizationAtPointSpecMap B s)).fiberToSpecResidueField z)) :
    HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s) := by
  let C := Localization.AtPrime s.asIdeal
  let g := localizationAtPointSpecMap B s
  let q := pullback.snd p g
  have hclosed : HasGeometricallyConnectedFibres
      (q.fiberToSpecResidueField (IsLocalRing.closedPoint C)) :=
    proper_local_closedFibre_geometricallyConnected_of_good_fibre q z hzgood
  have himage := geometricallyConnected_fibre_image_of_baseChange_fibre
    p g (IsLocalRing.closedPoint C) hclosed
  exact Eq.mp (congrArg (fun x : Spec (.of B) =>
    HasGeometricallyConnectedFibres (p.fiberToSpecResidueField x))
      (localizationAtPointSpecMap_closedPoint B s)) himage

theorem proper_affine_geometricallyConnected_fibre_of_specializes
    {B : Type u} [CommRing B] [IsNoetherianRing B] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of B)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (s t : Spec (.of B)) (hts : t ⤳ s)
    (ht : HasGeometricallyConnectedFibres (p.fiberToSpecResidueField t)) :
    HasGeometricallyConnectedFibres (p.fiberToSpecResidueField s) := by
  obtain ⟨z,hz⟩ := localizationAtPoint_exists_of_specializes B s t hts
  apply proper_affine_geometricallyConnected_fibre_of_localization_good_fibre p s z
  apply geometricallyConnected_baseChange_fibre_of_image p (localizationAtPointSpecMap B s) z
  exact Eq.mp (congrArg (fun x : Spec (.of B) =>
    HasGeometricallyConnectedFibres (p.fiberToSpecResidueField x)) hz.symm) ht
end VasiuICM
#print axioms VasiuICM.localizationAtPointSpecMap_closedPoint
#print axioms VasiuICM.proper_affine_geometricallyConnected_fibre_of_localization_good_fibre
#print axioms VasiuICM.proper_affine_geometricallyConnected_fibre_of_specializes
