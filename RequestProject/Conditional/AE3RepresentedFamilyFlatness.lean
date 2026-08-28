import RequestProject.Conditional.AE3RepresentedFamilyHopfAlgebra
import RequestProject.Conditional.AE3QuotientEqualizerFlatness

/-!
# Flatness of the represented `n`-chart coordinate equalizer from chart flatness

For the two-chart quotient-indexed diagram, flatness of the constructed
coordinate equalizer over the global base was reduced to flatness of the two
chart coordinate algebras over their own quotient bases
(`AE3QuotientEqualizerFlatness`).  This file does the same for the represented
`n`-chart diagram.

The mechanism is the same, in its `n`-chart form:

* Milnor patching for the chart evaluations (each evaluation is surjective with
  kernel exactly `I i • E`) makes the chart comparison
  `(R ⧸ I i) ⊗[R] E → B i` bijective — `FamilyChartEqualizer.chartComparison_bijective`,
  which needs no flatness;
* so flatness of `B i` over `R ⧸ I i` transports to the chart base change of
  `E`;
* and `⨅ i, I i = ⊥`, the source condition already carried by
  `ComponentIdealFamily`, together with finiteness of the chart index, upgrades
  chartwise flatness to flatness over the global base
  (`flat_of_component_flat`, i.e. Milnor patching for flat modules).

The consequence, `familyDescendedAffineGroupOfChartFlat`, builds the descended
affine group of the represented `n`-chart diagram with **no** flatness
hypothesis on the equalizer: only flatness of the chart coordinate algebras
over their own bases, together with the patching data already needed for the
descent.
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

/-- **The chart base change of the coordinate equalizer is the chart algebra.**
Under Milnor patching for the chart evaluations, the comparison
`(R ⧸ I i) ⊗[R] E → B i` is an isomorphism of `R ⧸ I i`-algebras.  No flatness
is used. -/
noncomputable def chartBaseChangeEquiv
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer)))
    (i : Chart) :
    ((R ⧸ I.ideal i) ⊗[R] F.coordinateEqualizer) ≃ₐ[R ⧸ I.ideal i] (Bᶠ) i :=
  AlgEquiv.ofBijective
    (FamilyChartEqualizer.chartComparison I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i)
    (FamilyChartEqualizer.chartComparison_bijective I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i
      (hsurj i) (hker i))

omit [Fintype Chart] in
/-- Chart flatness transports to the chart base change of the coordinate
equalizer. -/
theorem chartBaseChange_flat
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer)))
    (i : Chart) (hflat : Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    Module.Flat (R ⧸ I.ideal i) ((R ⧸ I.ideal i) ⊗[R] F.coordinateEqualizer) := by
  haveI := hflat
  exact Module.Flat.of_linearEquiv
    (chartBaseChangeEquiv O π hπ R₀ R M₀ G Chart I h F hsurj hker i).toLinearEquiv

/-- **Flatness of the represented `n`-chart coordinate equalizer from chart
flatness.**  Over the exhaustive closed cover `⨅ i, I i = ⊥` of the corrected
source data, with Milnor patching for the chart evaluations, flatness of the
coordinate equalizer over the global base follows from flatness of the chart
coordinate algebras over their own quotient bases. -/
theorem coordinateEqualizer_flat_of_chartFlat
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer)))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    Module.Flat R (F.coordinateEqualizer) :=
  QuotientBaseGeometry.ComponentIdealFamily.flat_of_component_flat I _
    (fun i => chartBaseChange_flat O π hπ R₀ R M₀ G Chart I h F hsurj hker i (hflat i))

/-- **The descended affine group of the represented `n`-chart diagram from
chart flatness.**  Flatness of the coordinate equalizer is no longer a
hypothesis: it is derived from flatness of the chart coordinate algebras. -/
noncomputable def familyDescendedAffineGroupOfChartFlat
    [Algebra.FiniteType R (F.coordinateEqualizer)]
    (hdist : ∀ (a : Chart) (s : Finset Chart),
      (⨅ i ∈ s, I.ideal i) ⊔ I.ideal a = ⨅ i ∈ s, (I.ideal i ⊔ I.ideal a))
    (hrange : FamilyChartEqualizer.ComulInRange I.ideal (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ)
      (FamilyChartEqualizer.chartComul I.ideal (Bᶠ)))
    (hsurj : ∀ i, Function.Surjective
      (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i))
    (hker : ∀ i, LinearMap.ker
        (FamilyChartEqualizer.evaluate (Bᶠ) (Qᶠ) (rlᶠ) (rrᶠ) i).toLinearMap =
      I.ideal i • (⊤ : Submodule R (F.coordinateEqualizer)))
    (hflat : ∀ i, Module.Flat (R ⧸ I.ideal i) ((Bᶠ) i)) :
    AffineGroupHopf R :=
  letI : Module.Flat R (F.coordinateEqualizer) :=
    coordinateEqualizer_flat_of_chartFlat O π hπ R₀ R M₀ G Chart I h F hsurj hker hflat
  familyDescendedAffineGroup O π hπ R₀ R M₀ G Chart I h F hdist hrange hsurj hker

end QuotientIndexedFamilyDiagram

end AE3RepresentedComponentPiClosure

end VasiuICM
