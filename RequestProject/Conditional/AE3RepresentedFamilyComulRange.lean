import RequestProject.Conditional.AE3RepresentedFamilyAmbientDescent
import RequestProject.Verified.FamilyChartComulRange

/-!
# The range condition of the represented `n`-chart diagram, without an ambient
comultiplication

`AE3RepresentedFamilyAmbientDescent` discharges the comultiplication range
condition of the represented `n`-chart diagram from an *ambient*
comultiplication on the ambient algebra of an ambient Milnor datum.  That is a
strong input: it presupposes a global group structure upstairs.

This file replaces it by the patching route of
`RequestProject/Verified/FamilyChartComulRange.lean`.  From an ambient Milnor
datum the chart evaluations are Milnor, hence the chart tensor comparisons are
bijective and every chart comultiplication has a canonical chart base-change
lift.  Over a base satisfying the distributivity law of `n`-fold patching, the
range condition then follows from *overlap compatibility* of those lifts —
a condition on the pairwise overlaps of the diagram only.

* `chartComparison_bijective_of_ambient` — Milnor patching of the chart
  evaluations from the ambient datum;
* `comulInRange_of_overlapCompatible` — the range condition;
* `familyDescendedAffineGroupOfOverlapCompatible` — the descended affine group
  of the represented `n`-chart diagram built with no ambient comultiplication.
-/

namespace VasiuICM

universe u

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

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

variable {A : Type u} [CommRing A] [Algebra R A]

/-- **Milnor patching of the chart evaluations from an ambient datum.**  The
chart comparison `(R ⧸ I i) ⊗[R] E → B i` of the represented `n`-chart
coordinate equalizer is bijective. -/
theorem chartComparison_bijective_of_ambient [DecidableEq Chart]
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A) (i : Chart) :
    Function.Bijective
      (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i) :=
  FamilyChartEqualizer.chartComparison_bijective I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i
    (D.evaluate_surjective i) (D.ker_evaluate i)

/-- **The comultiplication range condition from overlap compatibility.**  No
ambient comultiplication is used: the chart comultiplications are lifted
canonically to the chart base changes of the global tensor square, and the
only input is that those lifts agree on the pairwise overlaps. -/
theorem comulInRange_of_overlapCompatible [DecidableEq Chart]
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i))
    (hcompat : FamilyChartEqualizer.ComulOverlapCompatible I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (chartComparison_bijective_of_ambient O π hπ R₀ R M₀ G Chart I h F D)) :
    FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)) :=
  letI : Module.Flat R (F.coordinateEqualizer) :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h F
      (fun i => D.evaluate_surjective i) (fun i => D.ker_evaluate i) hflat
  FamilyChartEqualizer.comulInRange_of_overlapCompatible I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
    hdist (chartComparison_bijective_of_ambient O π hπ R₀ R M₀ G Chart I h F D) hcompat

/-- **The descended affine group of the represented `n`-chart diagram from
overlap compatibility.**  Compared with
`familyDescendedAffineGroupOfAmbientComul`, the ambient comultiplication is
gone: what replaces it is compatibility of the chart comultiplications on the
pairwise overlaps of the diagram. -/
noncomputable def familyDescendedAffineGroupOfOverlapCompatible [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i))
    (hcompat : FamilyChartEqualizer.ComulOverlapCompatible I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (chartComparison_bijective_of_ambient O π hπ R₀ R M₀ G Chart I h F D)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbient O π hπ R₀ R M₀ G Chart I h F D hdist
    (comulInRange_of_overlapCompatible O π hπ R₀ R M₀ G Chart I h F D hdist hflat hcompat)
    hflat

/-- Over a cover by pairwise disjoint (comaximal) charts the distributivity law
of `n`-fold patching is automatic, so overlap compatibility and chart flatness
are the only inputs left. -/
noncomputable def familyDescendedAffineGroupOfOverlapCompatibleOfComaximal
    [DecidableEq Chart] [Algebra.FiniteType R A]
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hco : ∀ i j : Chart, i ≠ j → IsCoprime (I.ideal i) (I.ideal j))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i))
    (hcompat : FamilyChartEqualizer.ComulOverlapCompatible I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (chartComparison_bijective_of_ambient O π hπ R₀ R M₀ G Chart I h F D)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfOverlapCompatible O π hπ R₀ R M₀ G Chart I h F D
    (FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime I.ideal hco)
    hflat hcompat

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
