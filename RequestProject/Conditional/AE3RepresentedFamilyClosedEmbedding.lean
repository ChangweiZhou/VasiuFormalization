import RequestProject.Conditional.AE3RepresentedFamilyAmbientDescent
import RequestProject.Verified.FamilyChartClosedEmbedding

/-!
# The represented `n`-chart descended group as a closed subgroup

`AE3RepresentedFamilyAmbientDescent` discharges the Milnor obligations of the
represented `n`-chart diagram from an ambient global algebra `A` surjecting
compatibly onto every represented chart coordinate algebra.  This file adds the
missing *closed embedding* half: if that ambient algebra is itself a Hopf
algebra over `R` and its chart quotient maps respect the three Hopf operations
chartwise — componentwise closed embeddings — then

* `familyAmbientHopfIdeal` — the kernel of the ambient coordinate map is an
  actual Hopf ideal of `A`;
* `familyAmbientQuotientEquiv` — the represented `n`-chart coordinate
  equalizer is `A ⧸` that Hopf ideal;
* `familyDescendedClosedSubgroup` — hence the descended group is a closed
  subgroup of the ambient affine group, with
  `familyDescendedClosedSubgroupCoordEquiv` identifying its coordinate
  algebra with the coordinate equalizer.

Only the componentwise data is used: no closedness of the global embedding is
assumed anywhere.  This is the quotient-indexed analogue of the componentwise
closed-embedding step, for an arbitrary finite family of charts.
-/

open TensorProduct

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
variable (Chart : Type u) [Fintype Chart] [DecidableEq Chart]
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

variable {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- **The Hopf ideal of the componentwise closed embedding.**  The kernel of
the ambient coordinate map of a represented `n`-chart ambient Milnor datum
whose chart quotient maps respect the three Hopf operations. -/
noncomputable def familyAmbientHopfIdeal
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hΔ : FamilyChartEqualizer.ComulEffectivity I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hcounitAmb : FamilyChartEqualizer.AmbientCounitCompatibility I.ideal (Bᶠ) D.chartMap)
    (hantipodeAmb :
      FamilyChartEqualizer.AmbientAntipodeCompatibility I.ideal (Bᶠ) D.chartMap)
    (hcomulAmb : FamilyChartEqualizer.AmbientComulCompatibility I.ideal D.compatible) :
    HopfIdeal R A :=
  FamilyChartEqualizer.milnorAmbientHopfIdeal I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
    (overlapAntipode O π hπ R₀ R M₀ G Chart I h)
    (restrictLeft_chartAntipode O π hπ R₀ R M₀ G Chart I h)
    (restrictRight_chartAntipode O π hπ R₀ R M₀ G Chart I h F)
    (overlapCounit O π hπ R₀ R M₀ G Chart I h)
    (overlapCounit_restrictLeft O π hπ R₀ R M₀ G Chart I h)
    (overlapCounit_restrictRight O π hπ R₀ R M₀ G Chart I h F)
    I.iInf_ideal_eq_bot hdist hΔ D hcounitAmb hantipodeAmb hcomulAmb

/-- **The represented `n`-chart coordinate equalizer is a quotient of the
ambient coordinate algebra by a Hopf ideal.** -/
noncomputable def familyAmbientQuotientEquiv
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hΔ : FamilyChartEqualizer.ComulEffectivity I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hcounitAmb : FamilyChartEqualizer.AmbientCounitCompatibility I.ideal (Bᶠ) D.chartMap)
    (hantipodeAmb :
      FamilyChartEqualizer.AmbientAntipodeCompatibility I.ideal (Bᶠ) D.chartMap)
    (hcomulAmb : FamilyChartEqualizer.AmbientComulCompatibility I.ideal D.compatible) :
    (A ⧸ (familyAmbientHopfIdeal O π hπ R₀ R M₀ G Chart I h F D hdist hΔ hcounitAmb
      hantipodeAmb hcomulAmb).toIdeal) ≃ₐ[R] F.coordinateEqualizer :=
  FamilyChartEqualizer.milnorAmbientQuotientEquiv I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
    (overlapAntipode O π hπ R₀ R M₀ G Chart I h)
    (restrictLeft_chartAntipode O π hπ R₀ R M₀ G Chart I h)
    (restrictRight_chartAntipode O π hπ R₀ R M₀ G Chart I h F)
    (overlapCounit O π hπ R₀ R M₀ G Chart I h)
    (overlapCounit_restrictLeft O π hπ R₀ R M₀ G Chart I h)
    (overlapCounit_restrictRight O π hπ R₀ R M₀ G Chart I h F)
    I.iInf_ideal_eq_bot hdist hΔ D hcounitAmb hantipodeAmb hcomulAmb

variable [Algebra.FiniteType R A]

/-- **The represented `n`-chart descended group is a closed subgroup of the
ambient group.**  This is the quotient-indexed componentwise-to-global closed
embedding: only the chartwise embeddings are supplied. -/
noncomputable def familyDescendedClosedSubgroup
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hΔ : FamilyChartEqualizer.ComulEffectivity I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hcounitAmb : FamilyChartEqualizer.AmbientCounitCompatibility I.ideal (Bᶠ) D.chartMap)
    (hantipodeAmb :
      FamilyChartEqualizer.AmbientAntipodeCompatibility I.ideal (Bᶠ) D.chartMap)
    (hcomulAmb : FamilyChartEqualizer.AmbientComulCompatibility I.ideal D.compatible) :
    (FamilyChartEqualizer.ambientAffineGroup R A).ClosedSubgroup :=
  ⟨familyAmbientHopfIdeal O π hπ R₀ R M₀ G Chart I h F D hdist hΔ hcounitAmb
    hantipodeAmb hcomulAmb⟩

/-- The coordinate algebra of that closed subgroup is the represented `n`-chart
coordinate equalizer. -/
noncomputable def familyDescendedClosedSubgroupCoordEquiv
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hΔ : FamilyChartEqualizer.ComulEffectivity I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hcounitAmb : FamilyChartEqualizer.AmbientCounitCompatibility I.ideal (Bᶠ) D.chartMap)
    (hantipodeAmb :
      FamilyChartEqualizer.AmbientAntipodeCompatibility I.ideal (Bᶠ) D.chartMap)
    (hcomulAmb : FamilyChartEqualizer.AmbientComulCompatibility I.ideal D.compatible) :
    (familyDescendedClosedSubgroup O π hπ R₀ R M₀ G Chart I h F D hdist hΔ
      hcounitAmb hantipodeAmb hcomulAmb).toAffineGroup.Coord ≃ₐ[R]
      F.coordinateEqualizer :=
  familyAmbientQuotientEquiv O π hπ R₀ R M₀ G Chart I h F D hdist hΔ hcounitAmb
    hantipodeAmb hcomulAmb

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
