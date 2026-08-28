import RequestProject.Conditional.AE3RepresentedQuotientPatching
import RequestProject.Conditional.AE3RepresentedQuotientComulRange
import RequestProject.Conditional.AE3RepresentedQuotientFiniteType

/-!
# Milnor patching supplies represented tensor effectivity

This small integration module combines the independently verified Milnor
chart comparison theorem with quotient-indexed comultiplication descent.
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
variable (G : FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)
variable (D : QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

/-- Milnor patching discharges both canonical chart-comparison obligations;
flatness of the actual represented equalizer is the sole remaining algebraic
hypothesis for quotient-indexed tensor effectivity. -/
theorem tensorEffectivity_of_flat
    [Module.Flat R D.coordinateEqualizer] :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D := by
  obtain ⟨hleft, hright⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  exact D.tensorEffectivity_of_flat_nativeComparisons
    O π hπ R₀ R M₀ G Chart I h hleft hright

/-- A root-built principal-open cover can be consumed without separately
assuming finite presentation of the represented equalizer.  The equalizer
is already finite type by the concrete two-chart pullback theorem, and the
base is noetherian, so Mathlib's finite-type-to-finite-presentation theorem
supplies exactly the instance required by the root smoothness criterion. -/
theorem tensorEffectivity_of_rootBigCellPrincipalCover_of_finiteType
    {p s : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p s R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell)
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  letI : Algebra.FinitePresentation R D.coordinateEqualizer :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact D.tensorEffectivity_of_rootBigCellPrincipalCover
    O π hπ R₀ R M₀ G Chart I h rootData bigCell cover hrange

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram

namespace AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)
variable (D : QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

/- Reduced Milnor patching discharges both canonical chart-comparison
obligations; flatness of the reduced represented equalizer is the remaining
algebraic hypothesis for quotient-indexed tensor effectivity. -/
theorem tensorEffectivity_of_flat
    [Module.Flat R D.coordinateEqualizer] :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D := by
  obtain ⟨hleft, hright⟩ :=
    D.nativeCoordinateComparisons_bijective O π hπ R₀ R M₀ G Chart I h
  exact D.tensorEffectivity_of_flat_nativeComparisons
    O π hπ R₀ R M₀ G Chart I h hleft hright

/- A concrete principal-open smooth cover of the reduced coordinate equalizer
discharges the global smoothness field used by the quotient-indexed AE.3
endpoint.  The finite-presentation hypothesis required by smooth locality is
derived from the already proved reduced finite-type theorem over the
noetherian base. -/
theorem coordinateEqualizer_smooth_of_principalSmoothCover
    (cover : H0PrimeRootBigCell.PrincipalSmoothCover R D.coordinateEqualizer) :
    Algebra.Smooth R D.coordinateEqualizer := by
  letI : Algebra.FiniteType R D.coordinateEqualizer :=
    D.coordinateEqualizer_finiteType O π hπ R₀ R M₀ G Chart I h
  letI : Algebra.FinitePresentation R D.coordinateEqualizer :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact cover.smooth

/- A source-facing form of the reduced smoothness criterion: it is enough to
give principal elements spanning the unit ideal and actual localized
equivalences from those basic opens of the equalizer to smooth `R`-algebras.
This is the precise Lean shape of the remaining SGA3/Vasiu amalgamated-chart
construction. -/
theorem coordinateEqualizer_smooth_of_localizedEquivCover
    {Index : Type u}
    (element : Index → D.coordinateEqualizer)
    (span_range_eq_top : Ideal.span (Set.range element) = ⊤)
    (ChartCoord : Index → Type u)
    [∀ i, CommRing (ChartCoord i)]
    [∀ i, Algebra R (ChartCoord i)]
    [∀ i, Algebra.Smooth R (ChartCoord i)]
    (localizedEquiv : ∀ i,
      Localization.Away (element i) ≃ₐ[R] ChartCoord i) :
    Algebra.Smooth R D.coordinateEqualizer :=
  D.coordinateEqualizer_smooth_of_principalSmoothCover
    O π hπ R₀ R M₀ G Chart I h
    (H0PrimeRootBigCell.PrincipalSmoothCover.ofLocalizedEquiv
      element span_range_eq_top ChartCoord localizedEquiv)

/- Root-big-cell principal covers are the source-shaped way to obtain the
principal smooth cover required above. -/
theorem coordinateEqualizer_smooth_of_rootBigCellPrincipalCover
    {p s : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p s R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) :
    Algebra.Smooth R D.coordinateEqualizer :=
  D.coordinateEqualizer_smooth_of_principalSmoothCover
    O π hπ R₀ R M₀ G Chart I h cover.toPrincipalSmoothCover

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
