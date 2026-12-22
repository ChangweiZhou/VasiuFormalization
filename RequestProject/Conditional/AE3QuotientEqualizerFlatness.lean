import RequestProject.Conditional.AE3RepresentedQuotientAffineGroup
import RequestProject.Conditional.AE3ContractedQuotientFlatness
import RequestProject.Verified.TwoIdealFlatPatching
import RequestProject.Concrete.FamilyIdealQuotientEqualizer
import RequestProject.Verified.FamilyModulePatching
import RequestProject.Verified.FamilyAlgebraPatching

/-!
# Algebraic flatness of the constructed coordinate equalizer

`AE3RepresentedQuotientAffineGroup` constructs the descended affine group over
the global base `R` from the two-chart quotient-indexed diagram, with the
single remaining algebraic hypothesis `[Module.Flat R E]` on the constructed
coordinate equalizer `E := D.coordinateEqualizer`.  Until now that hypothesis
was only supplied by a *geometric* input (projectivity, smoothness, or a
root-built principal-open cover of `E`).

This module supplies the purely algebraic route.  The two chart ideals
`I_left`, `I_right` of an exhaustive two-chart diagram satisfy
`I_left ⊓ I_right = ⊥`, so `Spec R = V(I_left) ∪ V(I_right)` is a closed cover
and the diagram is a Milnor square.  The represented Milnor patching theorem
`chartCoordinateBaseChangeEquiv` identifies the chart base change
`(R / I_s) ⊗[R] E` with the native chart coordinate algebra `B_s`.  Combining
this with the general two-ideal flatness reduction
`Module.Flat.of_inf_eq_bot_of_quotient_flat` gives:

* `coordinateEqualizer_flat_localizedModule_of_chartFlat` — given flatness of
  one chart coordinate algebra over its own quotient base, `E` is flat at
  every prime of `R` that misses the *other* chart ideal;

* `coordinateEqualizer_flat_of_chartFlat_of_overlapFlat` — `E` is flat over `R`
  as soon as both chart coordinate algebras are flat over their quotient bases
  and `E` is flat locally at the maximal ideals of the overlap
  `V(I_left + I_right)`;

* `coordinateEqualizer_flat_iff` — the resulting characterization: chart
  flatness plus overlap-local flatness is *equivalent* to flatness of `E`;

* `descendedAffineGroupOfChartFlat` — the descended affine group built from
  these purely algebraic inputs.

Milnor patching for flat modules (`Module.Flat.of_inf_eq_bot_of_chart_flat`)
now removes the overlap condition altogether, giving the unconditional forms

* `coordinateEqualizer_flat_of_chartFlat` and
  `coordinateEqualizer_flat_iff_chartFlat` — flatness of `E` over the global
  base is *equivalent* to flatness of the two chart coordinate algebras over
  their own quotient bases;

* `descendedAffineGroupOfChartFlatOnly` — the descended affine group built
  from chart flatness alone;

* `QuotientBaseGeometry.ComponentIdealFamily.flat_of_component_flat` — the
  same statement for a finite component ideal family (`n` charts).

So the flatness obligation of the quotient-indexed descent is exactly chart
flatness: no geometric hypothesis and no overlap hypothesis remain.

Finally, `n`-chart Milnor patching for modules
(`RequestProject/Verified/FamilyModulePatching.lean`) turns that flatness into
a descent statement:

* `QuotientBaseGeometry.ComponentIdealFamily.moduleEquivCompatibleFamily` — a
  flat module over a finite component ideal family satisfying the
  distributivity law is the equalizer of its chart base changes;

* `coordinateEqualizer_equivCompatibleCharts` and
  `coordinateEqualizer_eq_of_forall_chart_sub_mem` — for the two-chart diagram
  the distributivity law is automatic, so chart flatness alone makes the
  constructed coordinate equalizer the equalizer of its own chart base
  changes;

* `coordinateEqualizer_ringEquivCompatibleChartAlgebras` — the same statement
  at the ring level, via `n`-chart Milnor patching for flat algebras
  (`RequestProject/Verified/FamilyAlgebraPatching.lean`).
-/

namespace VasiuICM

universe u

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace QuotientBaseGeometry.ComponentIdealFamily

/-- **Flatness over the global base reduces to the multi-overlap, for an
arbitrary component ideal family.**  The defining condition `⨅ i, I_i = ⊥` of
a `ComponentIdealFamily` says exactly that the closed sets `V(I_i)` cover
`Spec R`; consequently an `R`-module whose base change to every component base
`R / I_i` is flat is flat away from the locus where every `⨅_{j ≠ i} I_j`
is contained in the prime.  This is the `n`-chart form of the flatness input
of the quotient-indexed descent. -/
theorem flat_of_component_flat_of_multiOverlapFlat {R : Type u} [CommRing R]
    {Index : Type u} (I : ComponentIdealFamily R Index)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hchart : ∀ i, Module.Flat (R ⧸ I.ideal i) ((R ⧸ I.ideal i) ⊗[R] M))
    (hoverlap : ∀ (P : Ideal R) [P.IsMaximal],
      (∀ i, (⨅ j ∈ ({i}ᶜ : Set Index), I.ideal j) ≤ P) →
        Module.Flat R (LocalizedModule P.primeCompl M)) :
    Module.Flat R M :=
  Module.Flat.of_iInf_eq_bot_of_quotient_flat I.ideal I.iInf_ideal_eq_bot M
    hchart hoverlap

/-- **Flatness over the global base from chart flatness alone, for a finite
component ideal family.**  The defining condition `⨅ i, I_i = ⊥` of a
`ComponentIdealFamily` is the exhaustive closed cover `Spec R = ⋃ V(I_i)`;
Milnor patching for flat modules then makes flatness of an `R`-module
equivalent to flatness of all its component base changes, with no condition at
the overlaps. -/
theorem flat_of_component_flat {R : Type u} [CommRing R]
    {Index : Type u} [Fintype Index] (I : ComponentIdealFamily R Index)
    (M : Type u) [AddCommGroup M] [Module R M]
    (hchart : ∀ i, Module.Flat (R ⧸ I.ideal i) ((R ⧸ I.ideal i) ⊗[R] M)) :
    Module.Flat R M := by
  classical
  refine Module.Flat.of_finset_iInf_eq_bot_of_chart_flat Finset.univ I.ideal ?_ M
    (fun i _ => hchart i)
  simpa using! I.iInf_ideal_eq_bot

/-- **The global base is the equalizer of an `n`-chart component family.**
Under the distributivity law of `FamilyIdealQuotientEqualizer`, the closed
cover condition `⨅ i, I_i = ⊥` of a `ComponentIdealFamily` makes `R` exactly
the ring of chartwise classes agreeing on all pairwise overlaps.  For a
two-chart family the distributivity law is automatic
(`FamilyIdealQuotientEqualizer.distributive_of_exhaustive`). -/
noncomputable def baseEquivCompatibleFamily {R : Type u} [CommRing R]
    {Index : Type u} [Fintype Index] (I : ComponentIdealFamily R Index)
    (hdist : ∀ (a : Index) (s : Finset Index),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a)) :
    R ≃+* FamilyIdealQuotientEqualizer.Compatible I.ideal :=
  FamilyIdealQuotientEqualizer.baseEquivCompatible I.ideal I.iInf_ideal_eq_bot hdist

/-- **A flat module is the equalizer of its chart base changes.**  For a finite
component ideal family satisfying the distributivity law of `n`-fold patching,
a flat `R`-module `M` is exactly the module of families of chartwise classes in
the chart base changes `M ⧸ (I_i · M) ≃ (R / I_i) ⊗[R] M` that agree on all
pairwise overlaps.  Both hypotheses are conditions on the base ring alone;
flatness transports them to `M`. -/
noncomputable def moduleEquivCompatibleFamily {R : Type u} [CommRing R]
    {Index : Type u} [Fintype Index] (I : ComponentIdealFamily R Index)
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Flat R M]
    (hdist : ∀ (a : Index) (s : Finset Index),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a)) :
    M ≃ₗ[R] FamilyModulePatching.Compatible (fun i => I.ideal i • (⊤ : Submodule R M)) :=
  FamilyModulePatching.flatBaseEquivCompatibleSMul I.ideal I.iInf_ideal_eq_bot hdist

end QuotientBaseGeometry.ComponentIdealFamily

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

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "Eᶜ" => D.coordinateEqualizer

/-- The two chart ideals of an exhaustive two-chart diagram intersect
trivially: this is the closed-cover (Milnor square) condition. -/
theorem chartIdeal_inf_eq_bot :
    I.ideal D.left ⊓ I.ideal D.right = ⊥ :=
  I.selected_inf_eq_bot D.left D.right D.exhaustive

/-- Flatness of the left chart coordinate algebra over its own quotient base
gives flatness of the left chart base change of the coordinate equalizer.
This is the represented Milnor-patching comparison. -/
theorem quotientBaseChange_flat_left
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left)) :
    Module.Flat (R ⧸ I.ideal D.left) ((R ⧸ I.ideal D.left) ⊗[R] Eᶜ) := by
  haveI := hL
  have key : Module.Flat (Sᶜ Side.left) ((Sᶜ Side.left) ⊗[R] Eᶜ) :=
    Module.Flat.of_linearEquiv
      (chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D
        Side.left).toLinearEquiv
  exact key

/-- Flatness of the right chart coordinate algebra over its own quotient base
gives flatness of the right chart base change of the coordinate equalizer. -/
theorem quotientBaseChange_flat_right
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Module.Flat (R ⧸ I.ideal D.right) ((R ⧸ I.ideal D.right) ⊗[R] Eᶜ) := by
  haveI := hR
  have key : Module.Flat (Sᶜ Side.right) ((Sᶜ Side.right) ⊗[R] Eᶜ) :=
    Module.Flat.of_linearEquiv
      (chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D
        Side.right).toLinearEquiv
  exact key

/-- Conversely, flatness of the coordinate equalizer over the global base
makes each chart coordinate algebra flat over its own quotient base. -/
theorem chartCoord_flat_of_flat [Module.Flat R Eᶜ] (s : Side) :
    Module.Flat (Sᶜ s) (Bᶜ s) := by
  haveI : Module.Flat (Sᶜ s) ((Sᶜ s) ⊗[R] Eᶜ) := inferInstance
  exact Module.Flat.of_linearEquiv
    (chartCoordinateBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h D s).symm.toLinearEquiv

/-- **Flatness of the coordinate equalizer away from the overlap.**  If the
right chart coordinate algebra is flat over its quotient base, then the
constructed coordinate equalizer is flat at every prime of `R` that does not
contain the left chart ideal.  No geometric input at all. -/
theorem coordinateEqualizer_flat_localizedModule_of_chartFlat
    {P : Ideal R} [P.IsPrime] (hP : ¬ I.ideal D.left ≤ P)
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Module.Flat R (LocalizedModule P.primeCompl Eᶜ) :=
  Module.Flat.of_inf_eq_bot_localizedModule
    (I := I.ideal D.right) (J := I.ideal D.left)
    (by rw [inf_comm]; exact chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D)
    hP _ (quotientBaseChange_flat_right O π hπ R₀ R M₀ G Chart I h D hR)

/-- The mirror statement: flatness of the left chart coordinate algebra gives
flatness of the equalizer at every prime missing the right chart ideal. -/
theorem coordinateEqualizer_flat_localizedModule_of_chartFlat'
    {P : Ideal R} [P.IsPrime] (hP : ¬ I.ideal D.right ≤ P)
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left)) :
    Module.Flat R (LocalizedModule P.primeCompl Eᶜ) :=
  Module.Flat.of_inf_eq_bot_localizedModule
    (I := I.ideal D.left) (J := I.ideal D.right)
    (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D)
    hP _ (quotientBaseChange_flat_left O π hπ R₀ R M₀ G Chart I h D hL)

/-- **Purely algebraic flatness of the constructed coordinate equalizer.**
If both chart coordinate algebras are flat over their own quotient bases and
the equalizer is flat locally at the maximal ideals of the overlap
`V(I_left + I_right)`, then it is flat over the global base. -/
theorem coordinateEqualizer_flat_of_chartFlat_of_overlapFlat
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right))
    (hoverlap : ∀ (P : Ideal R) [P.IsMaximal],
      I.ideal D.left ⊔ I.ideal D.right ≤ P →
        Module.Flat R (LocalizedModule P.primeCompl Eᶜ)) :
    Module.Flat R Eᶜ :=
  Module.Flat.of_inf_eq_bot_of_quotient_flat
    (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) _
    (quotientBaseChange_flat_left O π hπ R₀ R M₀ G Chart I h D hL)
    (quotientBaseChange_flat_right O π hπ R₀ R M₀ G Chart I h D hR)
    hoverlap

/-- **The flatness obligation is exactly an overlap obligation.**  Flatness of
the constructed coordinate equalizer over the global base is equivalent to
flatness of the two chart coordinate algebras over their quotient bases
together with local flatness at the maximal ideals of the overlap. -/
theorem coordinateEqualizer_flat_iff :
    Module.Flat R Eᶜ ↔
      (Module.Flat (Sᶜ Side.left) (Bᶜ Side.left) ∧
        Module.Flat (Sᶜ Side.right) (Bᶜ Side.right) ∧
        ∀ (P : Ideal R) [P.IsMaximal],
          I.ideal D.left ⊔ I.ideal D.right ≤ P →
            Module.Flat R (LocalizedModule P.primeCompl Eᶜ)) := by
  constructor
  · intro hE
    haveI := hE
    refine ⟨chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.left,
      chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.right,
      fun P _ hle => ?_⟩
    exact ((Module.flat_iff_quotient_flat_and_overlap
      (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) Eᶜ).mp hE).2.2 P hle
  · rintro ⟨hL, hR, hov⟩
    exact coordinateEqualizer_flat_of_chartFlat_of_overlapFlat
      O π hπ R₀ R M₀ G Chart I h D hL hR hov

/-- **The chart Tor obstruction of the coordinate equalizer vanishes.**  Given
flatness of the right chart coordinate algebra over its own quotient base, the
canonical map `I_left ⊗[R] E → E` is injective, i.e. `Tor₁ᴿ(R / I_left, E) = 0`.
So the ideal-wise Tor obstruction to flatness of the constructed coordinate
equalizer is not where the remaining difficulty lies. -/
theorem chartIdeal_rTensor_coordinateEqualizer_injective_left
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Function.Injective
      (LinearMap.rTensor Eᶜ (Submodule.subtype (I.ideal D.left))) :=
  Module.Flat.ideal_rTensor_injective_of_quotient_flat
    (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) _
    (quotientBaseChange_flat_right O π hπ R₀ R M₀ G Chart I h D hR)

/-- The mirror statement for the right chart ideal. -/
theorem chartIdeal_rTensor_coordinateEqualizer_injective_right
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left)) :
    Function.Injective
      (LinearMap.rTensor Eᶜ (Submodule.subtype (I.ideal D.right))) :=
  Module.Flat.ideal_rTensor_injective_of_quotient_flat
    (by rw [inf_comm]; exact chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) _
    (quotientBaseChange_flat_left O π hπ R₀ R M₀ G Chart I h D hL)

/-- **Disjoint charts need no overlap input at all.**  If the two chart ideals
are comaximal — i.e. the two closed charts are disjoint — then flatness of the
two chart coordinate algebras over their own quotient bases already gives
flatness of the constructed coordinate equalizer over the global base. -/
theorem coordinateEqualizer_flat_of_chartFlat_of_sup_eq_top
    (hsup : I.ideal D.left ⊔ I.ideal D.right = ⊤)
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Module.Flat R Eᶜ :=
  coordinateEqualizer_flat_of_chartFlat_of_overlapFlat
    O π hπ R₀ R M₀ G Chart I h D hL hR (fun P hP hle => by
      rw [hsup, top_le_iff] at hle
      exact absurd hle hP.ne_top)

/-- **Flatness of the constructed coordinate equalizer from chart flatness
alone.**  Milnor patching for flat modules removes the overlap hypothesis of
`coordinateEqualizer_flat_of_chartFlat_of_overlapFlat` entirely: flatness of
the two chart coordinate algebras over their own quotient bases already gives
flatness of the coordinate equalizer over the global base. -/
theorem coordinateEqualizer_flat_of_chartFlat
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Module.Flat R Eᶜ :=
  Module.Flat.of_inf_eq_bot_of_chart_flat
    (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) _
    (quotientBaseChange_flat_left O π hπ R₀ R M₀ G Chart I h D hL)
    (quotientBaseChange_flat_right O π hπ R₀ R M₀ G Chart I h D hR)

/-- Flatness of the actual contracted closure quotients on the two selected
components gives flatness of the constructed global coordinate equalizer.
This is the source-shaped form of the Milnor flat-patching step: no abstract
flatness hypothesis on the equalizer, and no separate overlap condition. -/
theorem coordinateEqualizer_flat_of_componentClosureFlat
    (hflat : ∀ i : Chart,
      Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    Module.Flat R Eᶜ := by
  apply coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D
  · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.left)
      (AE3RepresentedComponentPiClosure.closureInput
        O π hπ R₀ R M₀ G Chart I D.left).closureQuotient
    exact hflat D.left
  · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.right)
      (AE3RepresentedComponentPiClosure.closureInput
        O π hπ R₀ R M₀ G Chart I D.right).closureQuotient
    exact hflat D.right

/-- The packaged flat component closures produced by the contraction layer
provide exactly the component-quotient flatness required for the global
two-chart equalizer. -/
theorem coordinateEqualizer_flat_of_componentFlatClosureData
    (hflat : ∀ i : Chart,
      PiFlatClosureGroupData
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i)) :
    Module.Flat R Eᶜ :=
  coordinateEqualizer_flat_of_componentClosureFlat O π hπ R₀ R M₀ G Chart I h D
    (fun i => (hflat i).closure_flat)

/-- Global flatness of the constructed two-chart equalizer is equivalent to
flatness of the actual contracted closure quotient on every component.  The
reverse direction is Milnor patching; the forward direction uses the proved
ordinary chart-base-change equivalences and the diagram's exhaustiveness. -/
theorem coordinateEqualizer_flat_iff_componentClosureFlat :
    Module.Flat R Eᶜ ↔
      ∀ i : Chart,
        Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
          (AE3RepresentedComponentPiClosure.closureInput
            O π hπ R₀ R M₀ G Chart I i).closureQuotient := by
  constructor
  · intro hflat i
    haveI := hflat
    rcases D.exhaustive i with rfl | rfl
    · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.left)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I D.left).closureQuotient
      exact chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.left
    · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.right)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I D.right).closureQuotient
      exact chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.right
  · exact coordinateEqualizer_flat_of_componentClosureFlat O π hπ R₀ R M₀ G Chart I h D

/-- Smoothness of each actual contracted component quotient is a concrete
sufficient condition for global flatness of the quotient-indexed coordinate
equalizer.  The component flat closure packages and their coideal data are
constructed by the existing contraction theorem; this result only performs
the two-chart Milnor patching. -/
theorem coordinateEqualizer_flat_of_componentClosureSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i : Chart,
      Algebra.Smooth (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    Module.Flat R Eᶜ :=
  coordinateEqualizer_flat_of_componentFlatClosureData O π hπ R₀ R M₀ G Chart I h D
    (AE3RepresentedComponentPiClosure.flatClosureFamilyOfH0PrimeFlatOfSmooth
      O π hπ R₀ R M₀ G Chart I h0 hsmooth)

/-- The represented affine group over the global base obtained from smooth
actual contracted closures on the two component charts. -/
noncomputable def descendedAffineGroupOfComponentClosureSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i : Chart,
      Algebra.Smooth (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    AffineGroupHopf R := by
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_componentClosureSmooth
      O π hπ R₀ R M₀ G Chart I h D h0 hsmooth
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- **The flatness obligation of the quotient-indexed descent is exactly chart
flatness.**  Flatness of the constructed coordinate equalizer over the global
base is equivalent to flatness of the two chart coordinate algebras over their
own quotient bases; no overlap condition occurs. -/
theorem coordinateEqualizer_flat_iff_chartFlat :
    Module.Flat R Eᶜ ↔
      (Module.Flat (Sᶜ Side.left) (Bᶜ Side.left) ∧
        Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) := by
  refine ⟨fun hE => ?_, fun hLR =>
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D hLR.1 hLR.2⟩
  haveI := hE
  exact ⟨chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.left,
    chartCoord_flat_of_flat O π hπ R₀ R M₀ G Chart I h D Side.right⟩

/-- **The descended affine group from chart flatness alone.**  No geometric
input and no overlap hypothesis: only flatness of the two chart coordinate
algebras over their own quotient bases. -/
noncomputable def descendedAffineGroupOfChartFlatOnly
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    AffineGroupHopf R := by
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D hL hR
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- **The descended affine group from purely algebraic flatness data.**  No
projectivity, smoothness, or root-built cover of the equalizer is assumed:
only flatness of the two chart coordinate algebras over their own quotient
bases, plus local flatness at the overlap.  (The overlap hypothesis is in fact
redundant; see `descendedAffineGroupOfChartFlatOnly`.) -/
noncomputable def descendedAffineGroupOfChartFlat
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right))
    (hoverlap : ∀ (P : Ideal R) [P.IsMaximal],
      I.ideal D.left ⊔ I.ideal D.right ≤ P →
        Module.Flat R (LocalizedModule P.primeCompl Eᶜ)) :
    AffineGroupHopf R := by
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_chartFlat_of_overlapFlat
      O π hπ R₀ R M₀ G Chart I h D hL hR hoverlap
  exact descendedAffineGroupOfFlat O π hπ R₀ R M₀ G Chart I h D

/-- **The coordinate equalizer is the equalizer of its own chart base
changes.**  Given only flatness of the two chart coordinate algebras over
their own quotient bases, the constructed coordinate equalizer `E` is
recovered from the chart quotients `E ⧸ (I_i · E) ≃ (R / I_i) ⊗[R] E`: an
element of `E` is the same thing as a family of chartwise elements agreeing on
the pairwise overlaps.  This is `n`-chart Milnor patching for modules,
specialised to the two-chart diagram, where the distributivity hypothesis is
automatic. -/
noncomputable def coordinateEqualizer_equivCompatibleCharts
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Eᶜ ≃ₗ[R] FamilyModulePatching.Compatible
      (fun i => I.ideal i • (⊤ : Submodule R Eᶜ)) := by
  classical
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D hL hR
  have hsurj : Function.Surjective (fun b : Bool => if b then D.left else D.right) := by
    intro k
    rcases D.exhaustive k with rfl | rfl
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
  letI : Fintype Chart := Fintype.ofSurjective _ hsurj
  exact FamilyModulePatching.flatBaseEquivCompatibleSMulOfTwoCharts (M := Eᶜ)
    I.ideal D.left D.right D.exhaustive I.iInf_ideal_eq_bot

/-- Chart flatness makes the chartwise-class map of the coordinate equalizer
injective: an element of `E` vanishing in both chart base changes is zero. -/
theorem coordinateEqualizer_eq_of_forall_chart_sub_mem
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right))
    {x y : Eᶜ} (hxy : ∀ i, x - y ∈ I.ideal i • (⊤ : Submodule R Eᶜ)) : x = y := by
  classical
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D hL hR
  have hmem : x - y ∈ ⨅ i, (I.ideal i • (⊤ : Submodule R Eᶜ)) :=
    (Submodule.mem_iInf _).mpr hxy
  have hle : (⨅ i, (I.ideal i • (⊤ : Submodule R Eᶜ)))
      ≤ (I.ideal D.left • (⊤ : Submodule R Eᶜ)) ⊓ (I.ideal D.right • ⊤) :=
    le_inf (iInf_le _ _) (iInf_le _ _)
  have hbot : (I.ideal D.left • (⊤ : Submodule R Eᶜ)) ⊓ (I.ideal D.right • ⊤) = ⊥ := by
    rw [← Module.Flat.inf_smul_top (M := Eᶜ) (I.ideal D.left) (I.ideal D.right),
      chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D, Submodule.bot_smul]
  have : x - y = 0 := by
    have := hle hmem
    rwa [hbot] at this
  exact sub_eq_zero.mp this

/-- **The coordinate equalizer is the equalizer of its chart algebras.**  The
ring-level form of `coordinateEqualizer_equivCompatibleCharts`: from chart
flatness alone, `E` is isomorphic as a ring to the ring of families of
chartwise elements of the chart algebras `E ⧸ (I_i · E)` that agree on the
pairwise overlaps. -/
noncomputable def coordinateEqualizer_ringEquivCompatibleChartAlgebras
    (hL : Module.Flat (Sᶜ Side.left) (Bᶜ Side.left))
    (hR : Module.Flat (Sᶜ Side.right) (Bᶜ Side.right)) :
    Eᶜ ≃+* FamilyIdealQuotientEqualizer.Compatible
      (FamilyAlgebraPatching.chartIdeal Eᶜ I.ideal) := by
  classical
  letI : Module.Flat R Eᶜ :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D hL hR
  have hsurj : Function.Surjective (fun b : Bool => if b then D.left else D.right) := by
    intro k
    rcases D.exhaustive k with rfl | rfl
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
  letI : Fintype Chart := Fintype.ofSurjective _ hsurj
  exact FamilyAlgebraPatching.flatAlgebraEquivCompatibleOfTwoCharts (A := Eᶜ)
    I.ideal D.left D.right D.exhaustive I.iInf_ideal_eq_bot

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

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "Eᶜ" => D.coordinateEqualizer

/-- The two chart ideals of an exhaustive reduced-path two-chart diagram
intersect trivially.  This is the same closed-cover condition as in the full
diagram; the reduced-overlap route only changes the right restriction map. -/
theorem chartIdeal_inf_eq_bot :
    I.ideal D.left ⊓ I.ideal D.right = ⊥ :=
  I.selected_inf_eq_bot D.left D.right D.exhaustive

/-- Flatness of the left reduced-path chart coordinate algebra over its
quotient base gives flatness of the left base change of the reduced
coordinate equalizer. -/
theorem quotientBaseChange_flat_left
    (hL : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.left)
      (Bᶜ QuotientIndexedTwoChartDiagram.Side.left)) :
    Module.Flat (R ⧸ I.ideal D.left) ((R ⧸ I.ideal D.left) ⊗[R] Eᶜ) := by
  haveI := hL
  obtain ⟨hleft, _hright⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  have key : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.left)
      ((Sᶜ QuotientIndexedTwoChartDiagram.Side.left) ⊗[R] Eᶜ) :=
    Module.Flat.of_linearEquiv
      ((AlgEquiv.ofBijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left)
        hleft).toLinearEquiv)
  exact key

/-- Flatness of the right reduced-path chart coordinate algebra over its
quotient base gives flatness of the right base change of the reduced
coordinate equalizer. -/
theorem quotientBaseChange_flat_right
    (hR : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.right)
      (Bᶜ QuotientIndexedTwoChartDiagram.Side.right)) :
    Module.Flat (R ⧸ I.ideal D.right) ((R ⧸ I.ideal D.right) ⊗[R] Eᶜ) := by
  haveI := hR
  obtain ⟨_hleft, hright⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  have key : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.right)
      ((Sᶜ QuotientIndexedTwoChartDiagram.Side.right) ⊗[R] Eᶜ) :=
    Module.Flat.of_linearEquiv
      ((AlgEquiv.ofBijective
        (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right)
        hright).toLinearEquiv)
  exact key

/-- Milnor patching for flat modules on the reduced-overlap route: flatness
of the two source chart coordinate algebras over their quotient bases implies
flatness of the reduced coordinate equalizer over the global base. -/
theorem coordinateEqualizer_flat_of_chartFlat
    (hL : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.left)
      (Bᶜ QuotientIndexedTwoChartDiagram.Side.left))
    (hR : Module.Flat (Sᶜ QuotientIndexedTwoChartDiagram.Side.right)
      (Bᶜ QuotientIndexedTwoChartDiagram.Side.right)) :
    Module.Flat R Eᶜ :=
  Module.Flat.of_inf_eq_bot_of_chart_flat
    (chartIdeal_inf_eq_bot O π hπ R₀ R M₀ G Chart I h D) _
    (quotientBaseChange_flat_left O π hπ R₀ R M₀ G Chart I h D hL)
    (quotientBaseChange_flat_right O π hπ R₀ R M₀ G Chart I h D hR)

/-- Flat component closure quotients give flatness of the reduced-path
coordinate equalizer. -/
theorem coordinateEqualizer_flat_of_componentClosureFlat
    (hflat : ∀ i : Chart,
      Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    Module.Flat R Eᶜ := by
  apply coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h D
  · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.left)
      (AE3RepresentedComponentPiClosure.closureInput
        O π hπ R₀ R M₀ G Chart I D.left).closureQuotient
    exact hflat D.left
  · change Module.Flat (AE3RepresentedComponentPiClosure.chartBase R Chart I D.right)
      (AE3RepresentedComponentPiClosure.closureInput
        O π hπ R₀ R M₀ G Chart I D.right).closureQuotient
    exact hflat D.right

/-- Smoothness of each actual contracted component quotient is a concrete
sufficient condition for flatness of the reduced-path coordinate equalizer. -/
theorem coordinateEqualizer_flat_of_componentClosureSmooth
    (h0 : AE3RepresentedPiClosure.H0PrimeFlat O π R₀ M₀ G)
    (hsmooth : ∀ i : Chart,
      Algebra.Smooth (AE3RepresentedComponentPiClosure.chartBase R Chart I i)
        (AE3RepresentedComponentPiClosure.closureInput
          O π hπ R₀ R M₀ G Chart I i).closureQuotient) :
    Module.Flat R Eᶜ :=
  coordinateEqualizer_flat_of_componentClosureFlat O π hπ R₀ R M₀ G Chart I h D
    (fun i =>
      (AE3RepresentedComponentPiClosure.flatClosureFamilyOfH0PrimeFlatOfSmooth
        O π hπ R₀ R M₀ G Chart I h0 hsmooth i).closure_flat)

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
