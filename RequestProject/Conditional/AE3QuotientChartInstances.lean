import RequestProject.Conditional.AE3RepresentedQuotientTensorDescent

/-!
# Global-base structures on the quotient-indexed chart coordinate rings

The two charts of the corrected-AE.3 diagram live over `R / I_left` and
`R / I_right`, and their overlap over `R / (I_left + I_right)`.  Several
modules need to regard the three coordinate rings as algebras over the global
base `R`, compatibly with the chart bases.

These structures used to be repeated verbatim in each consuming module.  Since
`local instance` restricts only the instance *attribute* and not the
declaration, the repeated copies clashed as soon as two of those modules were
imported together, which made the whole chain unbuildable.  They are declared
once here, without the instance attribute; a consumer activates them with

```
attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra …
```
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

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
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

/-- The left chart coordinate ring as an `R`-algebra. -/
noncomputable def leftCoordRAlgebra : Algebra R D.leftGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).toAlgebra

/-- The right chart coordinate ring as an `R`-algebra. -/
noncomputable def rightCoordRAlgebra : Algebra R D.rightGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).toAlgebra

/-- The overlap coordinate ring as an `R`-algebra. -/
noncomputable def overlapCoordRAlgebra : Algebra R D.overlapGroup.Coord :=
  (quotientOverlapScalarMap O π hπ R₀ R M₀ G Chart I h D.left D.right).toAlgebra

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra overlapCoordRAlgebra

/-- Compatibility of the left chart base with the global base. -/
noncomputable def leftCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.left) D.leftGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Compatibility of the right chart base with the global base. -/
noncomputable def rightCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.right) D.rightGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Compatibility of the overlap base with the global base. -/
noncomputable def overlapCoordScalarTower :
    IsScalarTower R (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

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
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

/- The left chart coordinate ring on the reduced-overlap route as an
`R`-algebra. -/
noncomputable def leftCoordRAlgebra : Algebra R D.leftGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.left).toAlgebra

/- The right chart coordinate ring on the reduced-overlap route as an
`R`-algebra. -/
noncomputable def rightCoordRAlgebra : Algebra R D.rightGroup.Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h D.right).toAlgebra

/- The overlap coordinate ring on the reduced-overlap route as an `R`-algebra. -/
noncomputable def overlapCoordRAlgebra : Algebra R D.overlapGroup.Coord :=
  (quotientOverlapScalarMap O π hπ R₀ R M₀ G Chart I h D.left D.right).toAlgebra

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra overlapCoordRAlgebra

/- Compatibility of the left chart base with the global base. -/
noncomputable def leftCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.left) D.leftGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/- Compatibility of the right chart base with the global base. -/
noncomputable def rightCoordScalarTower :
    IsScalarTower R (componentBase I.ideal D.right) D.rightGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/- Compatibility of the overlap base with the global base. -/
noncomputable def overlapCoordScalarTower :
    IsScalarTower R (OverlapRing R Chart I D.left D.right) D.overlapGroup.Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
