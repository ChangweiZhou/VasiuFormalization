import RequestProject.Conditional.AE3RepresentedQuotientFamilyDiagram
import RequestProject.Verified.FamilyChartHopfLaws

/-!
# Overlap compatibilities of the represented `n`-chart diagram

`AE3RepresentedQuotientFamilyDiagram` constructs, from the corrected source
data, the represented `n`-chart quotient-indexed diagram: the chart coordinate
algebras `B i`, the overlap coordinate algebras `Q i j`, the two families of
constructed restriction maps and their coordinate equalizer.

The general `n`-chart Hopf descent
(`RequestProject/Verified/FamilyChart*.lean`) takes as hypotheses that the
chart counits and the chart antipodes are compatible with the restrictions,
through an overlap counit `Q i j → R ⧸ (I i ⊔ I j)` and an overlap antipode
`Q i j → Q i j`.  This file supplies those data for the represented diagram and
**proves** the four compatibilities: they are the constructed restrictions'
bialgebra property, already available chartwise in
`AE3RepresentedQuotientRestrictions`, read at every ordered pair of charts.

Nothing here is assumed: the only input is the diagram itself, whose sole field
is full big-cell evidence on every ordered pair of charts.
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

attribute [local instance] chartCoordRAlgebra overlapCoordRAlgebra
  chartCoordScalarTower overlapCoordScalarTower

namespace QuotientIndexedFamilyDiagram

variable (F : QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I h)

/-- The overlap counit of the represented diagram: the counit of the
represented overlap group, over its own base `R ⧸ (I i ⊔ I j)`. -/
noncomputable def overlapCounit (i j : Chart) :
    overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j → R ⧸ (I.ideal i ⊔ I.ideal j) :=
  fun q => Coalgebra.counit (R := OverlapRing R Chart I i j) q

/-- The overlap antipode of the represented diagram: the antipode of the
represented overlap group, over its own base. -/
noncomputable def overlapAntipode (i j : Chart) :
    overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j →
      overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j :=
  fun q => HopfAlgebra.antipode (R := OverlapRing R Chart I i j) q

/-- **Left counit compatibility.**  The constructed left restriction carries
the chart counit of the `i`-th chart to the overlap counit. -/
theorem overlapCounit_restrictLeft (i j : Chart)
    (b : chartAlgebra O π hπ R₀ R M₀ G Chart I h i) :
    overlapCounit O π hπ R₀ R M₀ G Chart I h i j
        (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j b) =
      FamilyIdealQuotientEqualizer.toOverlapLeft I.ideal i j
        (FamilyChartEqualizer.chartCounit I.ideal
          (chartAlgebra O π hπ R₀ R M₀ G Chart I h) i b) :=
  quotientRestrictLeft_counit O π hπ R₀ R M₀ G Chart I h i j b

/-- **Right counit compatibility.** -/
theorem overlapCounit_restrictRight (i j : Chart)
    (b : chartAlgebra O π hπ R₀ R M₀ G Chart I h j) :
    overlapCounit O π hπ R₀ R M₀ G Chart I h i j
        (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j b) =
      FamilyIdealQuotientEqualizer.toOverlapRight I.ideal i j
        (FamilyChartEqualizer.chartCounit I.ideal
          (chartAlgebra O π hπ R₀ R M₀ G Chart I h) j b) :=
  quotientRestrictRight_counit O π hπ R₀ R M₀ G Chart I h i j (F.overlapEvidence i j) b

/-- **Left antipode compatibility.** -/
theorem restrictLeft_chartAntipode (i j : Chart)
    (b : chartAlgebra O π hπ R₀ R M₀ G Chart I h i) :
    restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j
        (FamilyChartEqualizer.chartAntipode I.ideal
          (chartAlgebra O π hπ R₀ R M₀ G Chart I h) i b) =
      overlapAntipode O π hπ R₀ R M₀ G Chart I h i j
        (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h i j b) :=
  quotientRestrictLeft_antipode O π hπ R₀ R M₀ G Chart I h i j b

/-- **Right antipode compatibility.** -/
theorem restrictRight_chartAntipode (i j : Chart)
    (b : chartAlgebra O π hπ R₀ R M₀ G Chart I h j) :
    restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j
        (FamilyChartEqualizer.chartAntipode I.ideal
          (chartAlgebra O π hπ R₀ R M₀ G Chart I h) j b) =
      overlapAntipode O π hπ R₀ R M₀ G Chart I h i j
        (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F i j b) :=
  quotientRestrictRight_antipode O π hπ R₀ R M₀ G Chart I h i j (F.overlapEvidence i j) b

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
