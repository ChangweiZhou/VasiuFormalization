import RequestProject.Vasiu.DominantIntegralStalkInjective
import RequestProject.Vasiu.SmoothCurveStalkValuation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! Actual flatness over a smooth integral curve from dominance. Neither
a degree nor a finite-flat hypothesis is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem flat_of_dominant_integral_to_smoothCurve
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (sY : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 sY]
    (f : X ⟶ Y) [IsDominant f] [QuasiCompact f] : Flat f := by
  apply Flat.of_stalkMap
  intro x
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : ValuationRing R := valuationRing_stalk_of_smoothCurve K sY (f x)
  letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
  have hi : Function.Injective (algebraMap R S) :=
    stalkMap_injective_of_dominant_integral f x
  letI : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have hf : Module.Flat R S :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
      (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  change (algebraMap R S).Flat
  exact RingHom.flat_algebraMap_iff.mpr hf

#print axioms flat_of_dominant_integral_to_smoothCurve
end VasiuICM.RationalExtension
