import RequestProject.Conditional.AE3RepresentedComponentMigration
import RequestProject.Conditional.AE3OverlapGroups

/-!
# Represented common ambients on component overlaps

For the component closures constructed inside represented general linear
groups, both restrictions to `R / (I_i + I_j)` canonically lie in the same
represented `GL`.  This removes the `CommonAmbientData` comparison boundary
from the represented path.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AE3RepresentedComponentPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

private noncomputable abbrev representedComponents :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I h

/-- The canonical represented common ambient over a pairwise overlap. -/
noncomputable def commonAmbientData (i j : Chart) :
    CommonAmbientData O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h) i j := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I i j
  letI : HopfAlgebra (componentBase I.ideal i)
      (GeneralLinearCoordinate.Coordinate G.Index (componentBase I.ideal i)) :=
    GeneralLinearCoordinate.hopfAlgebra G.Index (componentBase I.ideal i)
  letI : HopfAlgebra (OverlapRing R Chart I i j)
      (GeneralLinearCoordinate.Coordinate G.Index (OverlapRing R Chart I i j)) :=
    GeneralLinearCoordinate.hopfAlgebra G.Index (OverlapRing R Chart I i j)
  refine
    { Ambient := GeneralLinearCoordinate.affineGroup G.Index
        (OverlapRing R Chart I i j)
      leftEquiv := ?_
      rightEquiv := ?_ }
  · change
      ((GeneralLinearCoordinate.affineGroup G.Index
          (componentBase I.ideal i)).baseChange
        (OverlapRing R Chart I i j)).Coord ≃ₐc[OverlapRing R Chart I i j]
          (GeneralLinearCoordinate.affineGroup G.Index
            (OverlapRing R Chart I i j)).Coord
    exact GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
      (componentBase I.ideal i) (OverlapRing R Chart I i j)
  · letI := OverlapAE3Groups.rightOverlapAlgebra R Chart I i j
    letI : HopfAlgebra (componentBase I.ideal j)
        (GeneralLinearCoordinate.Coordinate G.Index (componentBase I.ideal j)) :=
      GeneralLinearCoordinate.hopfAlgebra G.Index (componentBase I.ideal j)
    change
      ((GeneralLinearCoordinate.affineGroup G.Index
          (componentBase I.ideal j)).baseChange
        (OverlapRing R Chart I i j)).Coord ≃ₐc[OverlapRing R Chart I i j]
          (GeneralLinearCoordinate.affineGroup G.Index
            (OverlapRing R Chart I i j)).Coord
    exact GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
      (componentBase I.ideal j) (OverlapRing R Chart I i j)

end AE3RepresentedComponentPiClosure

end VasiuICM
