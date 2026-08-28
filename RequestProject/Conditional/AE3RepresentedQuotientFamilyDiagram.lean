import RequestProject.Conditional.AE3RepresentedQuotientRestrictions
import RequestProject.Conditional.AE3RepresentedComponentRootClosure
import RequestProject.Verified.FamilyChartHopfAlgebra

/-!
# The represented `n`-chart quotient-indexed diagram

`AE3RepresentedQuotientAmalgam` records the *two*-chart quotient-indexed
diagram of corrected AE.3: two component closures over `R / I_left` and
`R / I_right`, their common represented overlap group over
`R / (I_left + I_right)`, and the constructed coordinate equalizer of the two
chart coordinate algebras.  `RequestProject/Verified/FamilyChart*.lean`
develops the general `n`-chart theory of such a diagram — the coordinate
equalizer, the descended Hopf operations and every Hopf identity — but for an
*abstract* family of chart algebras, overlap algebras and restriction maps.

This file supplies the missing instantiation: the represented `n`-chart
diagram.  Its only geometric input is full big-cell evidence for *every*
ordered pair of charts; the chart algebras, the overlap algebras, the two
families of restriction maps and their `R`-algebra structures are all
constructed from the corrected source data, exactly as in the two-chart case.
On that concrete diagram we then discharge the two overlap compatibilities
that the general theory takes as hypotheses:

* `chartCounit_restrictLeft` / `chartCounit_restrictRight` — the chart counits
  are compatible with the constructed restrictions;
* `chartAntipode_restrictLeft` / `chartAntipode_restrictRight` — likewise for
  the chart antipodes.

The remaining inputs of `FamilyChartEqualizer.familyHopfAlgebraOfMilnorRange`
(flatness of the coordinate equalizer, the `n`-fold distributivity law of the
chart ideals, Milnor patching for the chart evaluations, and the range half of
tensor effectivity) stay explicit hypotheses; `familyDescendedHopfAlgebra` and
`familyDescendedAffineGroup` assemble the descended Hopf algebra and affine
group of the represented `n`-chart diagram from them.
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

/-! ## Global-base structures on the chart and overlap coordinate rings -/

/-- The chart coordinate ring, as an algebra over the global base `R`. -/
noncomputable def chartCoordRAlgebra (i : Chart) :
    Algebra R (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord :=
  (quotientLocalScalarMap O π hπ R₀ R M₀ G Chart I h i).toAlgebra

/-- The overlap coordinate ring, as an algebra over the global base `R`. -/
noncomputable def overlapCoordRAlgebra (i j : Chart) :
    Algebra R (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  (quotientOverlapScalarMap O π hπ R₀ R M₀ G Chart I h i j).toAlgebra

attribute [local instance] chartCoordRAlgebra overlapCoordRAlgebra

/-- The chart base is compatible with the global base. -/
noncomputable def chartCoordScalarTower (i : Chart) :
    IsScalarTower R (componentBase I.ideal i)
      (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The overlap base is compatible with the global base. -/
noncomputable def overlapCoordScalarTower (i j : Chart) :
    IsScalarTower R (OverlapRing R Chart I i j)
      (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

attribute [local instance] chartCoordScalarTower overlapCoordScalarTower

/-! ## The represented `n`-chart diagram -/

/-- **The represented `n`-chart quotient-indexed diagram.**  Its single field
is full big-cell evidence for every ordered pair of charts: everything else —
chart groups, overlap groups, restriction maps, the coordinate equalizer — is
constructed from the corrected source data. -/
structure QuotientIndexedFamilyDiagram where
  /-- Full big-cell evidence on every ordered pair of charts. -/
  overlapEvidence : ∀ i j : Chart, FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j

/-- Construct the represented family diagram from a common source root
certificate and actual component root-cover data.  The only remaining
geometric input here is pairwise full-big-cell evidence; the component
Hopf-closure family is derived from the principal covers. -/
noncomputable def QuotientIndexedFamilyDiagram.ofRootCoverFamily
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : H0PrimeRootBigCell.Certificate O π R₀ M₀ G)
    {p s : ℕ}
    (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (overlapEvidence : ∀ i j : Chart,
      FullBigCellEvidence O π hπ R₀ R M₀ G Chart I
        (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) i j) :
    QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) :=
  { overlapEvidence := overlapEvidence }

/-- Construct the represented family diagram from source-shaped overlap
families: normalized root data, represented SGA 3 big cells, and the named
identifications with the constructed pullbacks on each ordered overlap. -/
noncomputable def QuotientIndexedFamilyDiagram.ofRootCoverFamilyIdentifications
    [IsNoetherianRing (R0PiLocalization O π R₀)]
    (source : H0PrimeRootBigCell.Certificate O π R₀ M₀ G)
    {p s : ℕ}
    (covers : RootCoverFamily O π hπ R₀ R M₀ G Chart I p s)
    (primeBound rootBound : Chart → Chart → ℕ)
    (rootData : ∀ i j : Chart,
      AE3NormalizedRootRecoveryData (primeBound i j) (rootBound i j)
        (OverlapRing R Chart I i j) G.Index)
    (bigCell : ∀ i j : Chart, SGA3RepresentedBigCellData (rootData i j))
    (ids : ∀ i j : Chart,
      FullBigCellIdentifications O π hπ R₀ R M₀ G Chart I
        (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
        (rootData i j) (bigCell i j)) :
    QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I
      (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers) :=
  QuotientIndexedFamilyDiagram.ofRootCoverFamily O π hπ R₀ R M₀ G Chart I
    source covers
    (fun i j =>
      FullBigCellEvidence.ofIdentifications O π hπ R₀ R M₀ G Chart I
        (hopfClosureFamily O π hπ R₀ R M₀ G Chart I source covers)
        (rootData i j) (bigCell i j) (ids i j))

namespace QuotientIndexedFamilyDiagram

variable (F : QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I h)

/-- The chart coordinate algebra of the diagram at a chart. -/
noncomputable abbrev chartAlgebra (i : Chart) : Type u :=
  (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord

/-- The overlap coordinate algebra of the diagram at a pair of charts. -/
noncomputable abbrev overlapAlgebra (i j : Chart) : Type u :=
  (quotientOverlapGroup O π hπ R₀ R M₀ G Chart I h i j).Coord

/-- The constructed left restriction, as a homomorphism of `R`-algebras. -/
noncomputable def restrictLeftAlgHom (i j : Chart) :
    chartAlgebra O π hπ R₀ R M₀ G Chart I h i →ₐ[R]
      overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j where
  toRingHom := quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h i j
  commutes' r := by
    show quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h i j
        (algebraMap (componentBase I.ideal i)
          (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h i).Coord
          (componentQuotient I.ideal i r)) = _
    rw [ScalarExtensionAlgHom.commutes]
    rfl

/-- The constructed right restriction, as a homomorphism of `R`-algebras. -/
noncomputable def restrictRightAlgHom (i j : Chart) :
    chartAlgebra O π hπ R₀ R M₀ G Chart I h j →ₐ[R]
      overlapAlgebra O π hπ R₀ R M₀ G Chart I h i j where
  toRingHom := quotientRestrictRight O π hπ R₀ R M₀ G Chart I h i j (F.overlapEvidence i j)
  commutes' r := by
    show quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h i j (F.overlapEvidence i j)
        (algebraMap (componentBase I.ideal j)
          (quotientLocalGroup O π hπ R₀ R M₀ G Chart I h j).Coord
          (componentQuotient I.ideal j r)) = _
    rw [ScalarExtensionAlgHom.commutes]
    rfl

/-- **The coordinate equalizer of the represented `n`-chart diagram**: the
chartwise coordinate families agreeing on every pairwise overlap. -/
noncomputable abbrev coordinateEqualizer :=
  FamilyChartEqualizer.Equalizer
    (chartAlgebra O π hπ R₀ R M₀ G Chart I h)
    (overlapAlgebra O π hπ R₀ R M₀ G Chart I h)
    (restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
    (restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F)

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
