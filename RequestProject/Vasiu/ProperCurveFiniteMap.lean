import RequestProject.Vasiu.CurveFiniteFibres
import RequestProject.Vasiu.SmoothCurveClosedPoints
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! Finite-map receiver deriving every fibre bound from original smooth-curve
geometry and the actual generic image. No finite-fibre premise. -/
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.RationalExtension

theorem isFinite_of_smoothCurve_generic_image_not_closed
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X]
    [NoetherianSpace X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX]
    (g : X ⟶ Y) [IsProper g]
    (hgeneric : ¬ IsClosed ({g (genericPoint X)} : Set Y)) : IsFinite g := by
  letI : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g
    (finite_fibres_of_generic_image_not_closed g g.continuous g.isClosedMap
      (fun x hx => isClosed_singleton_of_nongeneric_of_smoothCurve K sX x hx) hgeneric)
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

theorem isFinite_of_proper_smoothCurve_over_base
    (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 sX] [IsProper sX]
    (sY : Y ⟶ Spec (.of K)) [IsSeparated sY]
    (g : X ⟶ Y) (hbase : g ≫ sY = sX)
    (hgeneric : ¬ IsClosed ({g (genericPoint X)} : Set Y)) : IsFinite g := by
  letI : IsProper (g ≫ sY) := hbase.symm ▸ inferInstance
  letI : IsProper g := IsProper.of_comp g sY
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  letI : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian sX }
  exact isFinite_of_smoothCurve_generic_image_not_closed K sX g hgeneric

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.isFinite_of_smoothCurve_generic_image_not_closed

#print axioms VasiuICM.RationalExtension.isFinite_of_proper_smoothCurve_over_base
