import RequestProject.Conditional.AE3RepresentedFamilyFlatness
import RequestProject.Verified.FamilyChartAmbientMilnor
import RequestProject.Verified.FamilyChartAmbientComul
import RequestProject.Verified.FamilyIdealDistributivity
import RequestProject.Verified.FamilyIdealIdempotentDistributivity
import RequestProject.Verified.QuotientBaseFlatness

/-!
# Discharging the `n`-chart Milnor obligations of the represented diagram

`AE3RepresentedFamilyHopfAlgebra` assembles the descended Hopf algebra and
affine group of the represented `n`-chart diagram, but keeps two obligations as
explicit hypotheses:

* `hsurj` — every chart evaluation of the coordinate equalizer is surjective;
* `hker`  — its kernel is exactly `I i` times the equalizer;

and it also assumes `Algebra.FiniteType R E`.  For two charts these are
*theorems*, because the two-chart equalizer is a two-ideal pullback of two
surjections.  For more than two charts the pairwise overlap data of
`AE3RepresentedFamilyRestrictionKernels` no longer implies them.

This file supplies the standard replacement: an **ambient** global algebra `A`
surjecting compatibly onto every chart, subject to the two Milnor conditions of
`FamilyChartEqualizer.AmbientMilnorData`.  From one such datum all three
obligations are discharged at once, and the descended affine group of the
represented `n`-chart diagram is obtained with no patching hypothesis left:
only ideal distributivity, the comultiplication range condition, and flatness
of the chart coordinate algebras over their own quotient bases.

The one chart-side input that is unconditional here is
`chartAlgebra_annihilates`: the represented chart coordinate algebra really is
an algebra over its own quotient base `R ⧸ I i`.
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

omit [Fintype Chart] in
/-- **The chart coordinate algebra is an algebra over its own quotient base.**
Every element of the chart ideal acts as zero on the chart coordinate algebra.
This is the chart-side hypothesis of `ker_evaluate_eq_smul`, and it holds
unconditionally for the represented diagram. -/
theorem chartAlgebra_annihilates (i : Chart) (r : R) (hr : r ∈ I.ideal i) :
    algebraMap R ((Bᶠ) i) r = 0 := by
  rw [IsScalarTower.algebraMap_apply R (componentBase I.ideal i) ((Bᶠ) i)]
  have hzero : algebraMap R (componentBase I.ideal i) r = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 hr
  rw [hzero, map_zero]

/-- Ambient Milnor data for the represented `n`-chart diagram: a global algebra
`A` surjecting compatibly onto all the represented chart coordinate algebras,
with the two Milnor lifting conditions. -/
abbrev AmbientData (A : Type u) [CommRing A] [Algebra R A] :=
  FamilyChartEqualizer.AmbientMilnorData (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) I.ideal A

variable {A : Type u} [CommRing A] [Algebra R A]

omit [Fintype Chart] in
/-- The chart evaluations of the represented `n`-chart coordinate equalizer are
surjective. -/
theorem evaluate_surjective_of_ambient
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A) (i : Chart) :
    Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i) :=
  D.evaluate_surjective i

/-- The kernel of the chart evaluation of the represented `n`-chart coordinate
equalizer is exactly the chart ideal times the equalizer. -/
theorem ker_evaluate_of_ambient [DecidableEq Chart]
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A) (i : Chart) :
    LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer)) :=
  D.ker_evaluate i

/-- **Finite type of the represented `n`-chart coordinate equalizer** from a
finite-type ambient algebra. -/
theorem coordinateEqualizer_finiteType_of_ambient [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A) :
    Algebra.FiniteType R (F.coordinateEqualizer) :=
  D.finiteType

/-- The represented `n`-chart coordinate equalizer is noetherian. -/
theorem coordinateEqualizer_isNoetherianRing_of_ambient [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A) :
    IsNoetherianRing (F.coordinateEqualizer) :=
  D.isNoetherianRing

/-- **The descended affine group of the represented `n`-chart diagram from
ambient Milnor data.**  Neither surjectivity of the chart evaluations, nor the
computation of their kernels, nor finite type, nor flatness of the equalizer is
assumed: all four come from the ambient datum together with flatness of the
chart coordinate algebras over their own quotient bases. -/
noncomputable def familyDescendedAffineGroupOfAmbient [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hrange : FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  letI : Algebra.FiniteType R (F.coordinateEqualizer) := D.finiteType
  familyDescendedAffineGroupOfChartFlat O π hπ R₀ R M₀ G Chart I h F hdist hrange
    (fun i => D.evaluate_surjective i) (fun i => D.ker_evaluate i) hflat

local notation "TEᶠ" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I.ideal i) (Bᶠ)
    (F.coordinateEqualizer) (fun i => Ideal.Quotient.mk (I.ideal i))
    (FamilyChartEqualizer.chartScalarEvaluation I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ))

/-- **The comultiplication range condition of the represented `n`-chart
diagram from an ambient comultiplication.**  If the ambient algebra of an
ambient Milnor datum carries an `R`-algebra comultiplication inducing the chart
comultiplications, the range condition holds. -/
theorem comulInRange_of_ambientComul [DecidableEq Chart]
    (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a)) :
    FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)) :=
  FamilyChartEqualizer.comulInRange_of_ambientComul I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
    D comulA hcompat

/-- **The descended affine group of the represented `n`-chart diagram from an
ambient Hopf-style datum.**  Beyond flatness of the chart coordinate algebras
over their own quotient bases, the only remaining hypothesis is the ideal
distributivity law `hdist` of `n`-fold patching. -/
noncomputable def familyDescendedAffineGroupOfAmbientComul [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a))
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbient O π hπ R₀ R M₀ G Chart I h F D hdist
    (comulInRange_of_ambientComul O π hπ R₀ R M₀ G Chart I h F D comulA hcompat) hflat

/-- **The descended affine group of the represented `n`-chart diagram over a
cover by pairwise disjoint components.**  If the chart ideals are pairwise
comaximal — that is, the closed charts `V(I i)` are pairwise disjoint, so the
cover is by clopen pieces — the distributivity law of `n`-fold patching is
automatic, and flatness of the chart coordinate algebras over their own
quotient bases is the only hypothesis left besides the ambient datum. -/
noncomputable def familyDescendedAffineGroupOfAmbientComulOfComaximal [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a))
    (hco : ∀ i j : Chart, i ≠ j → IsCoprime (I.ideal i) (I.ideal j))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbientComul O π hπ R₀ R M₀ G Chart I h F D comulA hcompat
    (FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime I.ideal hco) hflat

/-- **The descended affine group of the represented `n`-chart diagram over a
cover by idempotent charts.**  If every chart ideal is generated by an
idempotent — the closed charts `V(I i)` are then clopen, but, unlike in the
comaximal case, they may overlap — the distributivity law of `n`-fold patching
is automatic, and flatness of the chart coordinate algebras over their own
quotient bases is the only hypothesis left besides the ambient datum. -/
noncomputable def familyDescendedAffineGroupOfAmbientComulOfIdempotent [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a))
    (e : Chart → R) (he : ∀ i, IsIdempotentElem (e i))
    (hI : ∀ i, I.ideal i = Ideal.span {e i})
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbientComul O π hπ R₀ R M₀ G Chart I h F D comulA hcompat
    (FamilyIdealQuotientEqualizer.distributive_of_isIdempotentElem I.ideal e he hI) hflat

/-- **The descended affine group of the represented `n`-chart diagram over a
chain of charts.**  A totally ordered family of chart ideals also satisfies the
distributivity law of `n`-fold patching automatically. -/
noncomputable def familyDescendedAffineGroupOfAmbientComulOfChain [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a))
    (hchain : ∀ i j : Chart, I.ideal i ≤ I.ideal j ∨ I.ideal j ≤ I.ideal i)
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbientComul O π hπ R₀ R M₀ G Chart I h F D comulA hcompat
    (FamilyIdealQuotientEqualizer.distributive_of_chain I.ideal hchain) hflat

omit [Fintype Chart] in
/-- **Chart flatness from global flatness.**  If a chart coordinate algebra is
flat over the global base `R`, it is flat over its own quotient base
`R ⧸ I i`.  This is a purely algebraic route to the flatness obligation of the
descent, needing neither smoothness nor local freeness. -/
theorem chartAlgebra_flat_of_flat (i : Chart) (hR : Module.Flat R ((Bᶠ) i)) :
    Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i) := by
  letI := hR
  exact Module.Flat.of_quotient_base (I.ideal i)

/-- **The descended affine group of the represented `n`-chart diagram from
global flatness of the chart coordinate algebras.**  The chart-flatness
obligation is discharged from flatness over the global base `R`. -/
noncomputable def familyDescendedAffineGroupOfAmbientComulOfGlobalFlat [DecidableEq Chart]
    [Algebra.FiniteType R A] (D : AmbientData O π hπ R₀ R M₀ G Chart I h F A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : Chart) (a : A),
      TEᶠ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        FamilyChartEqualizer.chartComul I.ideal (Bᶠ) i (D.chartMap i a))
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hflatR : ∀ i, Module.Flat R ((Bᶠ) i)) :
    AffineGroupHopf R :=
  familyDescendedAffineGroupOfAmbientComul O π hπ R₀ R M₀ G Chart I h F D comulA hcompat
    hdist (fun i => chartAlgebra_flat_of_flat O π hπ R₀ R M₀ G Chart I h i (hflatR i))

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
