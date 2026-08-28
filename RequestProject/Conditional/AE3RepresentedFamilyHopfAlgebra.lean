import RequestProject.Conditional.AE3RepresentedFamilyHopfCompatibility
import RequestProject.Verified.FamilyChartHopfAlgebra

/-!
# The descended Hopf algebra and affine group of the represented `n`-chart diagram

`AE3RepresentedQuotientFamilyDiagram` constructs the represented `n`-chart
quotient-indexed diagram and its coordinate equalizer `E`, and
`AE3RepresentedFamilyHopfCompatibility` proves the four overlap
compatibilities of its chart counits and chart antipodes.  This file assembles
the general `n`-chart descent
(`FamilyChartEqualizer.familyHopfAlgebraOfMilnorRange`) on that concrete
diagram.

What is *proved* here, rather than assumed:

* the overlap counit and overlap antipode are the represented overlap group's
  own counit and antipode, and all four compatibilities are theorems;
* the exhaustiveness `⨅ i, I i = ⊥` of the chart cover is the source condition
  already carried by `ComponentIdealFamily`, so it is never re-assumed;
* every Hopf identity of the descended structure — coassociativity, both
  counit identities and both antipode identities — comes from the general
  theory, where each is proved.

What remains an explicit hypothesis, exactly as on the two-chart diagram, is
the commutative algebra of the patching: flatness of the coordinate equalizer,
the `n`-fold distributivity law of the chart ideals, Milnor patching for the
chart evaluations (surjectivity, and kernel equal to `I i • E`), and the range
half of tensor effectivity for the chart comultiplications.  Finite type of the
coordinate equalizer is likewise an input of the affine-group packaging.
-/

open TensorProduct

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
variable (Chart : Type u) [Fintype Chart]
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

attribute [local instance] chartCoordRAlgebra overlapCoordRAlgebra
  chartCoordScalarTower overlapCoordScalarTower

namespace QuotientIndexedFamilyDiagram

variable (F : QuotientIndexedFamilyDiagram O π hπ R₀ R M₀ G Chart I h)

local notation "Bᶠ" => chartAlgebra O π hπ R₀ R M₀ G Chart I h
local notation "Qᶠ" => overlapAlgebra O π hπ R₀ R M₀ G Chart I h
local notation "rlᶠ" => restrictLeftAlgHom O π hπ R₀ R M₀ G Chart I h
local notation "rrᶠ" => restrictRightAlgHom O π hπ R₀ R M₀ G Chart I h F

/-- **The descended Hopf algebra of the represented `n`-chart diagram.**  The
comultiplication, counit and antipode are descended from the represented chart
groups, and every Hopf identity is proved by the general `n`-chart theory. -/
noncomputable def familyDescendedHopfAlgebra
    [Module.Flat R (F.coordinateEqualizer)]
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hrange : FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer))) :
    HopfAlgebra R (F.coordinateEqualizer) :=
  FamilyChartEqualizer.familyHopfAlgebraOfMilnorRange
    (I := I.ideal) (B := Bᶠ) (Q := Qᶠ) (rl := rlᶠ) (rr := rrᶠ)
    (antipodeOverlap := overlapAntipode O π hπ R₀ R M₀ G Chart I h)
    (hantipodeLeft := restrictLeft_chartAntipode O π hπ R₀ R M₀ G Chart I h)
    (hantipodeRight := restrictRight_chartAntipode O π hπ R₀ R M₀ G Chart I h F)
    (counitOverlap := overlapCounit O π hπ R₀ R M₀ G Chart I h)
    (hcounitLeft := overlapCounit_restrictLeft O π hπ R₀ R M₀ G Chart I h)
    (hcounitRight := overlapCounit_restrictRight O π hπ R₀ R M₀ G Chart I h F)
    (hbot := I.iInf_ideal_eq_bot) (hdist := hdist)
    (hrange := hrange) (hsurj := hsurj) (hker := hker)

/-- **The descended affine group of the represented `n`-chart diagram.**  Its
coordinate algebra is the constructed `n`-chart coordinate equalizer and its
Hopf structure is the descended one; no Hopf structure on the equalizer is
assumed. -/
noncomputable def familyDescendedAffineGroup
    [Module.Flat R (F.coordinateEqualizer)]
    [Algebra.FiniteType R (F.coordinateEqualizer)]
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hrange : FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer))) :
    AffineGroupHopf R where
  Coord := F.coordinateEqualizer
  hopfCoord := familyDescendedHopfAlgebra O π hπ R₀ R M₀ G Chart I h F hdist hrange hsurj hker

/-- The coordinate algebra of the descended affine group is precisely the
constructed `n`-chart coordinate equalizer. -/
theorem familyDescendedAffineGroup_coord
    [Module.Flat R (F.coordinateEqualizer)]
    [Algebra.FiniteType R (F.coordinateEqualizer)]
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hrange : FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer))) :
    (familyDescendedAffineGroup O π hπ R₀ R M₀ G Chart I h F
      hdist hrange hsurj hker).Coord = F.coordinateEqualizer := rfl

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
