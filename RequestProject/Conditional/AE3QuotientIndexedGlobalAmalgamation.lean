import RequestProject.Conditional.AE3GlobalAmalgamation
import RequestProject.Conditional.AE3RepresentedQuotientAffineGroup
import RequestProject.Conditional.AE3RepresentedGlobalClosedEmbedding
import RequestProject.Concrete.AffineGroupProperties
import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Audit.Attributes

/-!
# Quotient-indexed corrected AE.3 global amalgamation

This module is the reduced, quotient-indexed global consumer for the checked
two-chart affine group.  Unlike the legacy `FiniteAffineAmalgamDiagram`
interface, the local chart groups remain over their actual component bases
`R/I_left` and `R/I_right`; only the descended equalizer group is over `R`.
-/

namespace VasiuICM

universe u

namespace CorrectedAE3Global.QuotientIndexedReduced

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups
open AE3RepresentedComponentPiClosure

attribute [local instance]
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.leftCoordRAlgebra
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.rightCoordRAlgebra
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.overlapCoordRAlgebra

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

local notation "Side" => QuotientIndexedTwoChartDiagram.Side
local notation "Sᶜ" =>
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
    O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" =>
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartCoord
    O π hπ R₀ R M₀ G Chart I h D

/- The actual local affine group attached to a reduced quotient-indexed chart.
The base is not coerced to `R`: it is `R/I_left` on the left chart and
`R/I_right` on the right chart. -/
noncomputable def chartAffineGroup (s : Side) :
    AffineGroupHopf
      (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
        O π hπ R₀ R M₀ G Chart I h D s) :=
  match s with
  | QuotientIndexedTwoChartDiagram.Side.left => D.leftGroup
  | QuotientIndexedTwoChartDiagram.Side.right => D.rightGroup

variable (E :
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity
    O π hπ R₀ R M₀ G Chart I h D)

/- The reduced quotient-indexed global group over `R`, constructed from the
coordinate equalizer. -/
noncomputable def H_RPrime : AffineGroupHopf R :=
  E.DescendedAffineGroup

private theorem connectedSpace_primeSpectrum_of_algEquiv
    {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
    (hB : ConnectedSpace (PrimeSpectrum B)) (e : A ≃ₐ[K] B) :
    ConnectedSpace (PrimeSpectrum A) := by
  let hspec : PrimeSpectrum A ≃ₜ PrimeSpectrum B :=
    PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  exact hspec.symm.surjective.connectedSpace hspec.symm.continuous

/- Va3 §4.3.6's connected-fibre step for the reduced quotient-indexed
amalgam.  A field-valued point of `R` kills one of the two selected component
ideals because their intersection is zero; after installing the corresponding
quotient-base algebra structure on the field, the reduced chart-coordinate
base-change theorem identifies the descended fibre with that component
fibre. -/
theorem descendedFibresConnected_of_componentFibres
    (hleft : D.leftGroup.HasConnectedFibres)
    (hright : D.rightGroup.HasConnectedFibres) :
    E.DescendedAffineGroup.HasConnectedFibres := by
  intro K _ _
  letI : Module.Flat R D.coordinateEqualizer := E.flat
  change ConnectedSpace (PrimeSpectrum (K ⊗[R] D.coordinateEqualizer))
  have hcases := I.ideal_le_ker_or_ideal_le_ker D.left D.right
    (algebraMap R K) (I.selected_inf_eq_bot D.left D.right D.exhaustive)
  rcases hcases with hkill | hkill
  · letI : Algebra (componentBase I.ideal D.left) K :=
      componentBaseAlgebraOfIdealMapEqZero I.ideal D.left (algebraMap R K)
        (fun r hr => hkill hr)
    letI : IsScalarTower R (componentBase I.ideal D.left) K :=
      IsScalarTower.of_algebraMap_eq (by
        intro r
        simp)
    have hconn : ConnectedSpace
        (PrimeSpectrum (K ⊗[componentBase I.ideal D.left]
          D.leftGroup.Coord)) := hleft K
    let e : K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
        K ⊗[componentBase I.ideal D.left] D.leftGroup.Coord := by
      letI : Algebra (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) K := by
        change Algebra (componentBase I.ideal D.left) K
        infer_instance
      letI : IsScalarTower R (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) K := by
        change IsScalarTower R (componentBase I.ideal D.left) K
        infer_instance
      change K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
        K ⊗[Sᶜ QuotientIndexedTwoChartDiagram.Side.left]
          Bᶜ QuotientIndexedTwoChartDiagram.Side.left
      exact
        (Algebra.TensorProduct.cancelBaseChange R
            (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) K K
            D.coordinateEqualizer).symm.trans
          (Algebra.TensorProduct.congr
            (R := Sᶜ QuotientIndexedTwoChartDiagram.Side.left) (S := K)
            (AlgEquiv.refl : K ≃ₐ[K] K)
            (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartCoordinateBaseChangeEquiv
              O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.left))
    exact connectedSpace_primeSpectrum_of_algEquiv hconn e
  · letI : Algebra (componentBase I.ideal D.right) K :=
      componentBaseAlgebraOfIdealMapEqZero I.ideal D.right (algebraMap R K)
        (fun r hr => hkill hr)
    letI : IsScalarTower R (componentBase I.ideal D.right) K :=
      IsScalarTower.of_algebraMap_eq (by
        intro r
        simp)
    have hconn : ConnectedSpace
        (PrimeSpectrum (K ⊗[componentBase I.ideal D.right]
          D.rightGroup.Coord)) := hright K
    let e : K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
        K ⊗[componentBase I.ideal D.right] D.rightGroup.Coord := by
      letI : Algebra (Sᶜ QuotientIndexedTwoChartDiagram.Side.right) K := by
        change Algebra (componentBase I.ideal D.right) K
        infer_instance
      letI : IsScalarTower R (Sᶜ QuotientIndexedTwoChartDiagram.Side.right) K := by
        change IsScalarTower R (componentBase I.ideal D.right) K
        infer_instance
      change K ⊗[R] D.coordinateEqualizer ≃ₐ[K]
        K ⊗[Sᶜ QuotientIndexedTwoChartDiagram.Side.right]
          Bᶜ QuotientIndexedTwoChartDiagram.Side.right
      exact
        (Algebra.TensorProduct.cancelBaseChange R
            (Sᶜ QuotientIndexedTwoChartDiagram.Side.right) K K
            D.coordinateEqualizer).symm.trans
          (Algebra.TensorProduct.congr
            (R := Sᶜ QuotientIndexedTwoChartDiagram.Side.right) (S := K)
            (AlgEquiv.refl : K ≃ₐ[K] K)
            (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartCoordinateBaseChangeEquiv
              O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.right))
    exact connectedSpace_primeSpectrum_of_algEquiv hconn e

/- In the current represented affine-group formalization, `IsReductive` is
*by definition* `IsSplitReductive`, the weak weighted root-generation datum
(not SGA 3 split reductivity: no smoothness, reductive geometric fibres or root
datum; see `IsSplitReductiveSGA3`).  Thus the Va3 strictly-henselian
component splitness step is an actual theorem from local reductivity, not an
independent Prop-valued boundary. -/
theorem componentGroupsSplit_of_actualLocalReductive
    (hleft : AffineGroupHopf.IsReductive D.leftGroup)
    (hright : AffineGroupHopf.IsReductive D.rightGroup) :
    D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive :=
  ⟨hleft, hright⟩

-- Lean 4.31: structure field universes are no longer inferred; name the model universe.
universe uSGA in
/- Concrete SGA3 uniqueness/amalgam identification data: a split reductive
model over the global base together with the coordinate equivalence identifying
it with the descended quotient-indexed amalgam. -/
structure SGA3AmalgamIdentificationData where
  splitModel : AffineGroupHopf.{_, uSGA} R
  splitModel_split : splitModel.IsSplitReductive
  descendedCoordEquiv : splitModel.Coord ≃ₐc[R] E.DescendedAffineGroup.Coord

namespace SGA3AmalgamIdentificationData

theorem descended_isReductive
    (U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E) :
    AffineGroupHopf.IsReductive E.DescendedAffineGroup :=
  AffineGroupHopf.IsReductive.transport U.splitModel_split U.descendedCoordEquiv

end SGA3AmalgamIdentificationData

-- Lean 4.31: structure field universes are no longer inferred; name them.
universe uCCA uCGA in
/- Concrete componentwise closed-embedding data for the quotient-indexed
amalgam.  The chart embeddings live over the actual component bases
`R/I_left` and `R/I_right`; the global embedding is a closed subgroup of an
ambient affine group over `R` whose quotient coordinate Hopf algebra is the
descended group. -/
structure ComponentwiseClosedEmbeddingIdentificationData
    (U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E) where
  chartAmbient : (s : Side) → AffineGroupHopf.{_, uCCA} (Sᶜ s)
  chartIdeal : (s : Side) → HopfIdeal (Sᶜ s) (chartAmbient s).Coord
  chartCoordEquiv : (s : Side) →
    ((chartAmbient s).Coord ⧸ (chartIdeal s).toIdeal) ≃ₐc[Sᶜ s]
      (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s).Coord
  globalAmbient : AffineGroupHopf.{_, uCGA} R
  globalIdeal : HopfIdeal R globalAmbient.Coord
  globalCoordEquiv :
    (globalAmbient.Coord ⧸ globalIdeal.toIdeal) ≃ₐc[R]
      E.DescendedAffineGroup.Coord

namespace ComponentwiseClosedEmbeddingIdentificationData

def globalClosedSubgroup
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E}
    (C : ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U) :
    C.globalAmbient.ClosedSubgroup :=
  ⟨C.globalIdeal⟩

def chartClosedSubgroup
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E}
    (C : ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U) (s : Side) :
    (C.chartAmbient s).ClosedSubgroup :=
  ⟨C.chartIdeal s⟩

theorem global_inclusion_isClosedImmersion
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E}
    (C : ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U) :
    C.globalClosedSubgroup.inclusion.IsClosedImmersion :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion C.globalClosedSubgroup

/- Construct the closed-embedding identification package from actual
surjective coordinate bialgebra maps.  This is the Hopf-algebraic first
isomorphism theorem applied chartwise and globally. -/
noncomputable def ofSurjectiveBialgHom
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E}
    (chartAmbient : (s : Side) → AffineGroupHopf (Sᶜ s))
    (chartMap : (s : Side) →
      (chartAmbient s).Coord →ₐc[Sᶜ s]
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s).Coord)
    (chartSurj : ∀ s, Function.Surjective (chartMap s))
    (globalAmbient : AffineGroupHopf R)
    (globalMap : globalAmbient.Coord →ₐc[R] E.DescendedAffineGroup.Coord)
    (globalSurj : Function.Surjective globalMap) :
    ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U where
  chartAmbient := chartAmbient
  chartIdeal := fun s => HopfIdeal.kerOfSurjective (chartMap s) (chartSurj s)
  chartCoordEquiv := fun s =>
    HopfIdeal.quotientKerOfSurjectiveBialgEquiv (chartMap s) (chartSurj s)
  globalAmbient := globalAmbient
  globalIdeal := HopfIdeal.kerOfSurjective globalMap globalSurj
  globalCoordEquiv :=
    HopfIdeal.quotientKerOfSurjectiveBialgEquiv globalMap globalSurj

/-- Construct the componentwise closed-embedding identification data from the
actual reduced component schematic-closure quotients and the proved global
ambient bialgebra map. -/
noncomputable def ofReducedAmbientEffectivity
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E}
    (A :
      AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.AmbientGlobalEffectivity
        O π hπ R₀ R M₀ G Chart I h D) :
    ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U := by
  letI : Module.Flat R D.coordinateEqualizer := E.flat
  refine ofSurjectiveBialgHom
    O π hπ R₀ R M₀ G Chart I h D E
    (U := U)
    (fun s => match s with
      | QuotientIndexedTwoChartDiagram.Side.left =>
          AE3RepresentedComponentPiClosure.integralAmbient
            O π R₀ R M₀ G Chart I D.left
      | QuotientIndexedTwoChartDiagram.Side.right =>
          AE3RepresentedComponentPiClosure.integralAmbient
            O π R₀ R M₀ G Chart I D.right)
    (fun s => ?_)
    (fun s => ?_)
    (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.globalIntegralAmbient
      O π R₀ R M₀ G)
    (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientCoordinateBialgHom
      O π hπ R₀ R M₀ G Chart I h D A.chartCompatibility)
    (A.ambientCoordinateBialgHom_surjective O π hπ R₀ R M₀ G Chart I h D)
  · cases s with
    | left =>
        exact (AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkBialgHom
    | right =>
        exact (AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkBialgHom
  · cases s with
    | left =>
        exact (AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.left (h D.left)).ideal.mkBialgHom_surjective
    | right =>
        exact (AE3RepresentedComponentPiClosure.closedSubgroup
          O π hπ R₀ R M₀ G Chart I D.right (h D.right)).ideal.mkBialgHom_surjective

/-- The componentwise closed-embedding identification data with no ambient
effectivity input: both fields of that input are now theorems. -/
noncomputable def ofReducedAmbient
    {U : SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E} :
    ComponentwiseClosedEmbeddingIdentificationData
      O π hπ R₀ R M₀ G Chart I h D E U :=
  ofReducedAmbientEffectivity O π hπ R₀ R M₀ G Chart I h D E (U := U)
    (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientGlobalEffectivity
      O π hπ R₀ R M₀ G Chart I h D)

end ComponentwiseClosedEmbeddingIdentificationData

/- Concrete localized smooth chart data for the reduced coordinate equalizer.
This is the source-facing replacement for a bare
`Algebra.Smooth R D.coordinateEqualizer` hypothesis: each listed principal open
is identified with an explicitly smooth algebra over the global base `R`, and
the listed elements cover `Spec D.coordinateEqualizer`. -/
structure ReducedEqualizerLocalizedSmoothCover where
  Index : Type u
  element : Index → D.coordinateEqualizer
  span_range_eq_top : Ideal.span (Set.range element) = ⊤
  ChartCoord : Index → Type u
  chartCommRing : ∀ i, CommRing (ChartCoord i)
  chartAlgebra : ∀ i, Algebra R (ChartCoord i)
  chartSmooth : ∀ i, Algebra.Smooth R (ChartCoord i)
  localizedEquiv : ∀ i,
    letI : CommRing (ChartCoord i) := chartCommRing i
    letI : Algebra R (ChartCoord i) := chartAlgebra i
    Localization.Away (element i) ≃ₐ[R] ChartCoord i

namespace ReducedEqualizerLocalizedSmoothCover

theorem coordinateSmooth
    (C : ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D) :
    Algebra.Smooth R D.coordinateEqualizer := by
  letI (i : C.Index) : CommRing (C.ChartCoord i) := C.chartCommRing i
  letI (i : C.Index) : Algebra R (C.ChartCoord i) := C.chartAlgebra i
  letI (i : C.Index) : Algebra.Smooth R (C.ChartCoord i) := C.chartSmooth i
  exact D.coordinateEqualizer_smooth_of_localizedEquivCover
    O π hπ R₀ R M₀ G Chart I h
    C.element C.span_range_eq_top C.ChartCoord C.localizedEquiv

set_option maxHeartbeats 800000 in
/- Root-built big-cell principal charts give the explicit localized chart
cover required by the quotient-indexed global theorem package.  The smooth
chart algebra is the corresponding principal localization of the represented
big-cell domain, over the same global base `R`. -/
noncomputable def ofRootBigCellPrincipalCover
    {p s : ℕ} {n : Type u} [Fintype n] [DecidableEq n]
    (rootData : AE3NormalizedRootRecoveryData p s R n)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (cover : H0PrimeRootBigCell.RootBigCellPrincipalCover
      D.coordinateEqualizer rootData bigCell) :
    ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D where
  Index := cover.Cover
  element := cover.coverElement
  span_range_eq_top := cover.cover_span_eq_top
  ChartCoord := fun i =>
    Localization.Away (cover.coordinateMap (cover.coverElement i))
  chartCommRing := by
    intro i
    infer_instance
  chartAlgebra := by
    intro i
    infer_instance
  chartSmooth := by
    intro i
    letI : Algebra.Smooth R (representedBigCellDomain rootData bigCell.Torus).Coord :=
      H0PrimeRootBigCell.representedBigCellDomain_isSmooth
        rootData bigCell cover.torus_smooth
    letI : Algebra (representedBigCellDomain rootData bigCell.Torus).Coord
        (Localization.Away (cover.coordinateMap (cover.coverElement i))) := inferInstance
    letI : IsScalarTower R (representedBigCellDomain rootData bigCell.Torus).Coord
        (Localization.Away (cover.coordinateMap (cover.coverElement i))) := inferInstance
    letI : Algebra.Smooth (representedBigCellDomain rootData bigCell.Torus).Coord
        (Localization.Away (cover.coordinateMap (cover.coverElement i))) :=
      Algebra.Smooth.of_isLocalization_Away
        (cover.coordinateMap (cover.coverElement i))
    exact Algebra.Smooth.comp R
      (representedBigCellDomain rootData bigCell.Torus).Coord _
  localizedEquiv := by
    intro i
    let e : Localization.Away (cover.coverElement i) ≃ₐ[R]
        Localization.Away (cover.coordinateMap (cover.coverElement i)) :=
      AlgEquiv.ofBijective
        (Localization.awayMapₐ cover.coordinateMap (cover.coverElement i))
        (cover.localizedBigCell_bijective i)
    exact e

/- Compatible root charts on the two component closures construct the
localized smooth-cover input expected by the quotient-indexed global theorem.
The remaining hypotheses are the source-level SGA3/Vasiu data: a global
root-built chart over `R`, comparison maps from the two component root charts,
localized comparison equivalences, and the evaluation-kernel power
annihilation needed for Milnor localization. -/
noncomputable def ofCompatibleChartRootMapsOfEvaluationKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftEvaluationKernelPower : ∀ (i : cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i)) ^ m * x = 0)
    (rightEvaluationKernelPower : ∀ (i : cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i)) ^ m * x = 0) :
    ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D :=
  ofRootBigCellPrincipalCover O π hπ R₀ R M₀ G Chart I h D root bigCell
    (D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfEvaluationKernelPower
      O π hπ R₀ R M₀ G Chart I h root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible torus_smooth
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized
      leftEvaluationKernelPower rightEvaluationKernelPower)

end ReducedEqualizerLocalizedSmoothCover

/- The exact SGA3/Vasiu chart-comparison datum still missing at the smoothness
frontier.  It is not a smoothness or cover conclusion: it records the actual
global root chart over `R`, the component charts over `R/I_left` and
`R/I_right`, the comparison maps to the global big-cell domain, and the
localized comparison equivalences needed by Milnor localization. -/
structure GlobalRootChartComparisonData
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] where
  root : AE3NormalizedRootRecoveryData p s R n
  root₁ : AE3NormalizedRootRecoveryData p₁ s₁
    (componentBase I.ideal D.left) n₁
  root₂ : AE3NormalizedRootRecoveryData p₂ s₂
    (componentBase I.ideal D.right) n₂
  bigCell : SGA3RepresentedBigCellData root
  bigCell₁ : SGA3RepresentedBigCellData root₁
  bigCell₂ : SGA3RepresentedBigCellData root₂
  cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
    D.leftGroup.Coord root₁ bigCell₁
  cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
    D.rightGroup.Coord root₂ bigCell₂
  compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
    (representedBigCellDomain root bigCell.Torus).Coord
  compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
    (representedBigCellDomain root bigCell.Torus).Coord
  hbase₁ : ∀ r : R, compare₁
    (algebraMap (componentBase I.ideal D.left)
      (representedBigCellDomain root₁ bigCell₁.Torus).Coord
      (componentQuotient I.ideal D.left r)) =
    algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r
  hbase₂ : ∀ r : R, compare₂
    (algebraMap (componentBase I.ideal D.right)
      (representedBigCellDomain root₂ bigCell₂.Torus).Coord
      (componentQuotient I.ideal D.right r)) =
    algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r
  compatible :
    (compare₁.comp cover₁.coordinateMap.toRingHom).comp
        (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
      (compare₂.comp cover₂.coordinateMap.toRingHom).comp
        (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom
  torus_smooth : bigCell.Torus.IsSmooth
  compareLeftLocalized : ∀ i : cover₁.Cover,
    Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
      Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i)))
  hcompareLeftLocalized : ∀ i : cover₁.Cover,
    (compareLeftLocalized i).toRingEquiv.toRingHom =
      Localization.awayMap compare₁
        (cover₁.coordinateMap (cover₁.coverElement i))
  compareRightLocalized : ∀ i : cover₂.Cover,
    Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
      Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i)))
  hcompareRightLocalized : ∀ i : cover₂.Cover,
    (compareRightLocalized i).toRingEquiv.toRingHom =
      Localization.awayMap compare₂
        (cover₂.coordinateMap (cover₂.coverElement i))

namespace GlobalRootChartComparisonData

theorem left_ideal_scalar_eq_zero
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    {r : R} (hr : r ∈ I.ideal D.left) :
    algebraMap R (representedBigCellDomain C.root C.bigCell.Torus).Coord r = 0 := by
  have hq : componentQuotient I.ideal D.left r = 0 :=
    (componentQuotient_eq_zero_iff I.ideal D.left r).2 hr
  calc
    algebraMap R (representedBigCellDomain C.root C.bigCell.Torus).Coord r =
        C.compare₁
          (algebraMap (componentBase I.ideal D.left)
            (representedBigCellDomain C.root₁ C.bigCell₁.Torus).Coord
            (componentQuotient I.ideal D.left r)) := (C.hbase₁ r).symm
    _ = C.compare₁ 0 := by rw [hq, map_zero]
    _ = 0 := C.compare₁.map_zero

theorem right_ideal_scalar_eq_zero
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    {r : R} (hr : r ∈ I.ideal D.right) :
    algebraMap R (representedBigCellDomain C.root C.bigCell.Torus).Coord r = 0 := by
  have hq : componentQuotient I.ideal D.right r = 0 :=
    (componentQuotient_eq_zero_iff I.ideal D.right r).2 hr
  calc
    algebraMap R (representedBigCellDomain C.root C.bigCell.Torus).Coord r =
        C.compare₂
          (algebraMap (componentBase I.ideal D.right)
            (representedBigCellDomain C.root₂ C.bigCell₂.Torus).Coord
            (componentQuotient I.ideal D.right r)) := (C.hbase₂ r).symm
    _ = C.compare₂ 0 := by rw [hq, map_zero]
    _ = 0 := C.compare₂.map_zero

noncomputable def smoothCoverOfEvaluationKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    (leftEvaluationKernelPower : ∀ (i : C.cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (C.cover₁.coverElement i)) ^ m * x = 0)
    (rightEvaluationKernelPower : ∀ (i : C.cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (C.cover₂.coverElement i)) ^ m * x = 0) :
    ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D :=
  ReducedEqualizerLocalizedSmoothCover.ofCompatibleChartRootMapsOfEvaluationKernelPower
    O π hπ R₀ R M₀ G Chart I h D C.root C.root₁ C.root₂
    C.bigCell C.bigCell₁ C.bigCell₂ C.cover₁ C.cover₂
    C.compare₁ C.compare₂ C.hbase₁ C.hbase₂ C.compatible
    C.torus_smooth C.compareLeftLocalized C.hcompareLeftLocalized
    C.compareRightLocalized C.hcompareRightLocalized
    leftEvaluationKernelPower rightEvaluationKernelPower

noncomputable def smoothCoverOfOppositeCoordinateIdealMem
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    (leftOppositeCoordinateIdealMem : ∀ i : C.cover₁.Cover,
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (C.cover₁.coverElement i)) ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord))
    (rightOppositeCoordinateIdealMem : ∀ i : C.cover₂.Cover,
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (C.cover₂.coverElement i)) ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord)) :
    ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D :=
  ReducedEqualizerLocalizedSmoothCover.ofRootBigCellPrincipalCover
    O π hπ R₀ R M₀ G Chart I h D C.root C.bigCell
    (D.rootBigCellPrincipalCoverOfCompatibleChartRootMapsOfOppositeCoordinateIdealMem
      O π hπ R₀ R M₀ G Chart I h C.root C.root₁ C.root₂
      C.bigCell C.bigCell₁ C.bigCell₂ C.cover₁ C.cover₂
      C.compare₁ C.compare₂ C.hbase₁ C.hbase₂ C.compatible
      C.torus_smooth C.compareLeftLocalized C.hcompareLeftLocalized
      C.compareRightLocalized C.hcompareRightLocalized
      leftOppositeCoordinateIdealMem rightOppositeCoordinateIdealMem)

end GlobalRootChartComparisonData

-- Lean 4.31: structure field universes are no longer inferred; name them.
universe uIA uIC uIG in
/- Source-shaped form of Va3 §4.3.6's final IND/amalgamated-sum step.  The
overlap group is the actual represented overlap group already built in the
reduced two-chart diagram; the component groups are the actual quotient-base
groups `D.leftGroup` and `D.rightGroup`; the descended group is the actual
equalizer affine group `E.DescendedAffineGroup`.

The remaining unformalized source inputs are named separately, following the
paragraph after the proof of
`${H^\prime_1}_{R_{12}}={H^\prime_2}_{R_{12}}$`: connected fibres, splitness
over the strictly henselian component bases, SGA3 uniqueness over the overlap
and generic fibre, and the componentwise closed-embedding identification in
`GL(M)`.  This is narrower than the previous generic
`reductive_of_effective_quotient_descent` field and is the next Target M
theorem to prove from the cited SGA3/IND mathematics. -/
structure INDAmalgamatedReductivityData
    (LocalIsReductiveAffineGroup :
      (s : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D s) → Prop)
    (GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop) where
  localReductive :
    ∀ s, LocalIsReductiveAffineGroup s
      (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s)
  /-- Source: after overlap equality, the fibres of the amalgamated group are
  connected because the component fibres are connected.  This is now stated
  using the actual coordinate-ring fibre predicate for the two quotient-base
  affine groups. -/
  componentFibresConnected :
    D.leftGroup.HasConnectedFibres ∧ D.rightGroup.HasConnectedFibres
  /-- Source: over the strictly henselian component bases `R/I_i`, the local
  reductive groups are split.  In this formalization this is the actual
  `IsSplitReductive` datum pair for the two represented component groups. -/
  componentGroupsSplit :
    D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive
  /-- Source: SGA3 Exp. XXIV/XXVI uniqueness identifies the split reductive
  group over `R` whose generic fibre is `H'` with the amalgamated quotient
  group obtained from the two component closures.  The conclusion is concrete:
  a split model plus a coordinate bialgebra equivalence to the descended
  affine group. -/
  sga3AmalgamIdentification :
    E.DescendedAffineGroup.HasConnectedFibres →
    (D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive) →
    SGA3AmalgamIdentificationData.{u, uIA} O π hπ R₀ R M₀ G Chart I h D E
  /-- Source: the morphism from the SGA3 split model to `GL(M)` is a closed
  embedding because it is a closed embedding after pullback to each component
  base `R/I_i`. -/
  componentwiseClosedEmbeddingIdentifiesClosure :
    (hconnected : E.DescendedAffineGroup.HasConnectedFibres) →
    (hsplit : D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive) →
    (U : SGA3AmalgamIdentificationData.{u, uIA} O π hπ R₀ R M₀ G Chart I h D E) →
    ComponentwiseClosedEmbeddingIdentificationData.{u, uIC, uIG, uIA}
      O π hπ R₀ R M₀ G Chart I h D E U
  /-- Adapter from the actual represented affine-group reductivity predicate
  to the endpoint predicate used by the caller.  For the source-faithful
  endpoint this is normally the identity. -/
  globalReductive_of_actualReductive :
    AffineGroupHopf.IsReductive E.DescendedAffineGroup →
    GlobalIsReductiveAffineGroup E.DescendedAffineGroup
  descendedFibresConnected_proof : E.DescendedAffineGroup.HasConnectedFibres :=
    descendedFibresConnected_of_componentFibres
      O π hπ R₀ R M₀ G Chart I h D E
      componentFibresConnected.1 componentFibresConnected.2
  sga3AmalgamIdentification_proof :
    SGA3AmalgamIdentificationData.{u, uIA} O π hπ R₀ R M₀ G Chart I h D E :=
    sga3AmalgamIdentification
      descendedFibresConnected_proof componentGroupsSplit
  componentwiseClosedEmbeddingIdentifiesClosure_proof :
    ComponentwiseClosedEmbeddingIdentificationData.{u, uIC, uIG, uIA}
      O π hπ R₀ R M₀ G Chart I h D E
      sga3AmalgamIdentification_proof :=
    componentwiseClosedEmbeddingIdentifiesClosure
      descendedFibresConnected_proof componentGroupsSplit
      sga3AmalgamIdentification_proof

namespace INDAmalgamatedReductivityData

/-- The componentwise closed-embedding identification is no longer an input.

`ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbient` constructs it
for every SGA3 amalgam identification, using the proved global ambient
effectivity of the represented reduced two-chart diagram. -/
noncomputable def ofSga3Identification
    {LocalIsReductiveAffineGroup :
      (s : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D s) → Prop}
    {GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop}
    (localReductive :
      ∀ s, LocalIsReductiveAffineGroup s
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s))
    (componentFibresConnected :
      D.leftGroup.HasConnectedFibres ∧ D.rightGroup.HasConnectedFibres)
    (componentGroupsSplit :
      D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive)
    (sga3AmalgamIdentification :
      E.DescendedAffineGroup.HasConnectedFibres →
      (D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive) →
      SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E)
    (globalReductive_of_actualReductive :
      AffineGroupHopf.IsReductive E.DescendedAffineGroup →
      GlobalIsReductiveAffineGroup E.DescendedAffineGroup) :
    INDAmalgamatedReductivityData O π hπ R₀ R M₀ G Chart I h D E
      LocalIsReductiveAffineGroup GlobalIsReductiveAffineGroup where
  localReductive := localReductive
  componentFibresConnected := componentFibresConnected
  componentGroupsSplit := componentGroupsSplit
  sga3AmalgamIdentification := sga3AmalgamIdentification
  componentwiseClosedEmbeddingIdentifiesClosure := fun _ _ U =>
    ComponentwiseClosedEmbeddingIdentificationData.ofReducedAmbient
      O π hπ R₀ R M₀ G Chart I h D E (U := U)
  globalReductive_of_actualReductive := globalReductive_of_actualReductive

/-- The source-faithful specialization in which the local reductivity
predicate is the actual represented one.

Three of the five previous inputs are now discharged: component splitness is
the actual local reductivity (`IsReductive` is by definition the weak
root-generation predicate `IsSplitReductive` in this formalization, not SGA 3
reductivity), the componentwise closed-embedding identification is the proved
global ambient effectivity, and the endpoint adapter is the identity.  What
remains is exactly the two named Va3 §4.3.6 source inputs: connected component
fibres and the SGA3 amalgam identification. -/
noncomputable def ofActualLocalReductive
    (localReductive :
      ∀ s, AffineGroupHopf.IsReductive
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s))
    (componentFibresConnected :
      D.leftGroup.HasConnectedFibres ∧ D.rightGroup.HasConnectedFibres)
    (sga3AmalgamIdentification :
      E.DescendedAffineGroup.HasConnectedFibres →
      (D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive) →
      SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E) :
    INDAmalgamatedReductivityData O π hπ R₀ R M₀ G Chart I h D E
      (fun _ => AffineGroupHopf.IsReductive)
      AffineGroupHopf.IsReductive :=
  ofSga3Identification O π hπ R₀ R M₀ G Chart I h D E
    localReductive componentFibresConnected
    (componentGroupsSplit_of_actualLocalReductive
      O π hπ R₀ R M₀ G Chart I h D
      (localReductive QuotientIndexedTwoChartDiagram.Side.left)
      (localReductive QuotientIndexedTwoChartDiagram.Side.right))
    sga3AmalgamIdentification
    (fun hred => hred)

theorem globalReductive
    {LocalIsReductiveAffineGroup :
      (s : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D s) → Prop}
    {GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop}
    (A : INDAmalgamatedReductivityData
      O π hπ R₀ R M₀ G Chart I h D E
      LocalIsReductiveAffineGroup GlobalIsReductiveAffineGroup) :
    GlobalIsReductiveAffineGroup E.DescendedAffineGroup :=
  A.globalReductive_of_actualReductive
    A.sga3AmalgamIdentification_proof.descended_isReductive

end INDAmalgamatedReductivityData

/- Smoothness and reductivity descent for the quotient-indexed reduced cover.
The local reductivity predicates are allowed to live over the actual quotient
bases of the charts, while the global predicate is over `R`.  The smoothness
input is no longer a conclusion-shaped descent field: it is concrete
principal-open chart data over the global base, from which the coordinate
smoothness theorem is derived. -/
structure QuotientIndexedCoverDescentTheorems where
  LocalIsReductiveAffineGroup :
    (s : Side) →
      AffineGroupHopf
        (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
          O π hπ R₀ R M₀ G Chart I h D s) → Prop
  GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop
  smoothCover : ReducedEqualizerLocalizedSmoothCover
    O π hπ R₀ R M₀ G Chart I h D
  localReductive :
    ∀ s, LocalIsReductiveAffineGroup s
      (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s)
  reductive_of_effective_quotient_descent :
    (∀ s, LocalIsReductiveAffineGroup s
      (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s)) →
      GlobalIsReductiveAffineGroup E.DescendedAffineGroup

namespace QuotientIndexedCoverDescentTheorems

/- Build the quotient-indexed global theorem package from explicit smooth-cover
data and the source-shaped IND/amalgamated reductivity datum.  Compared with
passing `reductive_of_effective_quotient_descent` directly, this pins the
remaining reductivity boundary to the actual Va3 §4.3.6 final-step hypotheses
recorded by `INDAmalgamatedReductivityData`. -/
noncomputable def ofINDAmalgamatedReductivityData
    (smoothCover : ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D)
    (LocalIsReductiveAffineGroup :
      (side : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D side) → Prop)
    (GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop)
    (A : INDAmalgamatedReductivityData
      O π hπ R₀ R M₀ G Chart I h D E
      LocalIsReductiveAffineGroup GlobalIsReductiveAffineGroup) :
    QuotientIndexedCoverDescentTheorems
      O π hπ R₀ R M₀ G Chart I h D E where
  LocalIsReductiveAffineGroup := LocalIsReductiveAffineGroup
  GlobalIsReductiveAffineGroup := GlobalIsReductiveAffineGroup
  smoothCover := smoothCover
  localReductive := A.localReductive
  reductive_of_effective_quotient_descent := fun _ =>
    A.globalReductive O π hπ R₀ R M₀ G Chart I h D E

/-- Package the quotient-indexed global theorems from concrete smooth-cover
data plus the two remaining Va3 §4.3.6 source inputs: connected component
fibres and the SGA3 amalgam identification.

`reductive_of_effective_quotient_descent`, component splitness and the
componentwise closed-embedding identification are all discharged. -/
noncomputable def ofActualLocalReductive
    (smoothCover : ReducedEqualizerLocalizedSmoothCover
      O π hπ R₀ R M₀ G Chart I h D)
    (localReductive :
      ∀ s, AffineGroupHopf.IsReductive
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D s))
    (componentFibresConnected :
      D.leftGroup.HasConnectedFibres ∧ D.rightGroup.HasConnectedFibres)
    (sga3AmalgamIdentification :
      E.DescendedAffineGroup.HasConnectedFibres →
      (D.leftGroup.IsSplitReductive ∧ D.rightGroup.IsSplitReductive) →
      SGA3AmalgamIdentificationData O π hπ R₀ R M₀ G Chart I h D E) :
    QuotientIndexedCoverDescentTheorems
      O π hπ R₀ R M₀ G Chart I h D E :=
  ofINDAmalgamatedReductivityData O π hπ R₀ R M₀ G Chart I h D E
    smoothCover (fun _ => AffineGroupHopf.IsReductive)
    AffineGroupHopf.IsReductive
    (INDAmalgamatedReductivityData.ofActualLocalReductive
      O π hπ R₀ R M₀ G Chart I h D E
      localReductive componentFibresConnected sga3AmalgamIdentification)

/- Build the quotient-indexed global theorem package from a named
global/component root-chart comparison datum plus the two remaining
evaluation-kernel power lemmas. -/
noncomputable def ofGlobalRootChartComparisonData
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    (leftEvaluationKernelPower : ∀ (i : C.cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (C.cover₁.coverElement i)) ^ m * x = 0)
    (rightEvaluationKernelPower : ∀ (i : C.cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (C.cover₂.coverElement i)) ^ m * x = 0)
    (LocalIsReductiveAffineGroup :
      (side : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D side) → Prop)
    (GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop)
    (localReductive :
      ∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side))
    (reductive_of_effective_quotient_descent :
      (∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side)) →
        GlobalIsReductiveAffineGroup E.DescendedAffineGroup) :
    QuotientIndexedCoverDescentTheorems
      O π hπ R₀ R M₀ G Chart I h D E where
  LocalIsReductiveAffineGroup := LocalIsReductiveAffineGroup
  GlobalIsReductiveAffineGroup := GlobalIsReductiveAffineGroup
  smoothCover :=
    C.smoothCoverOfEvaluationKernelPower
      O π hπ R₀ R M₀ G Chart I h D
      leftEvaluationKernelPower rightEvaluationKernelPower
  localReductive := localReductive
  reductive_of_effective_quotient_descent :=
    reductive_of_effective_quotient_descent

/- Build the quotient-indexed global theorem package from the named
global/component root-chart comparison datum and the sharper opposite-coordinate
ideal-membership theorem for the canonical lifted chart elements.  The
evaluation-kernel power hypotheses are then proved by the reduced Milnor
patching layer. -/
noncomputable def ofGlobalRootChartComparisonDataOfOppositeCoordinateIdealMem
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (C : GlobalRootChartComparisonData
      O π hπ R₀ R M₀ G Chart I h D
      (p := p) (s := s) (p₁ := p₁) (s₁ := s₁)
      (p₂ := p₂) (s₂ := s₂) (n := n) (n₁ := n₁) (n₂ := n₂))
    (leftOppositeCoordinateIdealMem : ∀ i : C.cover₁.Cover,
      (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
            (C.cover₁.coverElement i)) ∈
        I.ideal D.right • (⊤ : Submodule R D.rightGroup.Coord))
    (rightOppositeCoordinateIdealMem : ∀ i : C.cover₂.Cover,
      (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h)
          (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
            (C.cover₂.coverElement i)) ∈
        I.ideal D.left • (⊤ : Submodule R D.leftGroup.Coord))
    (LocalIsReductiveAffineGroup :
      (side : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D side) → Prop)
    (GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop)
    (localReductive :
      ∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side))
    (reductive_of_effective_quotient_descent :
      (∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side)) →
        GlobalIsReductiveAffineGroup E.DescendedAffineGroup) :
    QuotientIndexedCoverDescentTheorems
      O π hπ R₀ R M₀ G Chart I h D E where
  LocalIsReductiveAffineGroup := LocalIsReductiveAffineGroup
  GlobalIsReductiveAffineGroup := GlobalIsReductiveAffineGroup
  smoothCover :=
    C.smoothCoverOfOppositeCoordinateIdealMem
      O π hπ R₀ R M₀ G Chart I h D
      leftOppositeCoordinateIdealMem rightOppositeCoordinateIdealMem
  localReductive := localReductive
  reductive_of_effective_quotient_descent :=
    reductive_of_effective_quotient_descent

/- Build the quotient-indexed global theorem package from the actual
SGA3/Vasiu root-chart comparison data rather than from a separate smooth-cover
hypothesis. -/
noncomputable def ofCompatibleChartRootMapsOfEvaluationKernelPower
    {p s p₁ s₁ p₂ s₂ : ℕ}
    {n n₁ n₂ : Type u}
    [Fintype n] [DecidableEq n]
    [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (root : AE3NormalizedRootRecoveryData p s R n)
    (root₁ : AE3NormalizedRootRecoveryData p₁ s₁
      (componentBase I.ideal D.left) n₁)
    (root₂ : AE3NormalizedRootRecoveryData p₂ s₂
      (componentBase I.ideal D.right) n₂)
    (bigCell : SGA3RepresentedBigCellData root)
    (bigCell₁ : SGA3RepresentedBigCellData root₁)
    (bigCell₂ : SGA3RepresentedBigCellData root₂)
    (cover₁ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
      D.leftGroup.Coord root₁ bigCell₁)
    (cover₂ : H0PrimeRootBigCell.RootBigCellPrincipalCover.{u, u, u}
      D.rightGroup.Coord root₂ bigCell₂)
    (compare₁ : (representedBigCellDomain root₁ bigCell₁.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (compare₂ : (representedBigCellDomain root₂ bigCell₂.Torus).Coord →+*
      (representedBigCellDomain root bigCell.Torus).Coord)
    (hbase₁ : ∀ r : R, compare₁
      (algebraMap (componentBase I.ideal D.left)
        (representedBigCellDomain root₁ bigCell₁.Torus).Coord
        (componentQuotient I.ideal D.left r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (hbase₂ : ∀ r : R, compare₂
      (algebraMap (componentBase I.ideal D.right)
        (representedBigCellDomain root₂ bigCell₂.Torus).Coord
        (componentQuotient I.ideal D.right r)) =
      algebraMap R (representedBigCellDomain root bigCell.Torus).Coord r)
    (compatible :
      (compare₁.comp cover₁.coordinateMap.toRingHom).comp
          (D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom =
        (compare₂.comp cover₂.coordinateMap.toRingHom).comp
          (D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h).toRingHom)
    (torus_smooth : bigCell.Torus.IsSmooth)
    (compareLeftLocalized : ∀ i : cover₁.Cover,
      Localization.Away (cover₁.coordinateMap (cover₁.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₁ (cover₁.coordinateMap (cover₁.coverElement i))))
    (hcompareLeftLocalized : ∀ i : cover₁.Cover,
      (compareLeftLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₁
          (cover₁.coordinateMap (cover₁.coverElement i)))
    (compareRightLocalized : ∀ i : cover₂.Cover,
      Localization.Away (cover₂.coordinateMap (cover₂.coverElement i)) ≃ₐ[ℤ]
        Localization.Away (compare₂ (cover₂.coordinateMap (cover₂.coverElement i))))
    (hcompareRightLocalized : ∀ i : cover₂.Cover,
      (compareRightLocalized i).toRingEquiv.toRingHom =
        Localization.awayMap compare₂
          (cover₂.coordinateMap (cover₂.coverElement i)))
    (leftEvaluationKernelPower : ∀ (i : cover₁.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateLeftAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftLeftCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₁.coverElement i)) ^ m * x = 0)
    (rightEvaluationKernelPower : ∀ (i : cover₂.Cover)
      (x : D.coordinateEqualizer),
      D.evaluateRightAlgHom O π hπ R₀ R M₀ G Chart I h x = 0 →
      ∃ m, (D.liftRightCoordinate O π hπ R₀ R M₀ G Chart I h
        (cover₂.coverElement i)) ^ m * x = 0)
    (LocalIsReductiveAffineGroup :
      (side : Side) →
        AffineGroupHopf
          (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.chartBase
            O π hπ R₀ R M₀ G Chart I h D side) → Prop)
    (GlobalIsReductiveAffineGroup : AffineGroupHopf R → Prop)
    (localReductive :
      ∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side))
    (reductive_of_effective_quotient_descent :
      (∀ side, LocalIsReductiveAffineGroup side
        (chartAffineGroup O π hπ R₀ R M₀ G Chart I h D side)) →
        GlobalIsReductiveAffineGroup E.DescendedAffineGroup) :
    QuotientIndexedCoverDescentTheorems
      O π hπ R₀ R M₀ G Chart I h D E where
  LocalIsReductiveAffineGroup := LocalIsReductiveAffineGroup
  GlobalIsReductiveAffineGroup := GlobalIsReductiveAffineGroup
  smoothCover :=
    ReducedEqualizerLocalizedSmoothCover.ofCompatibleChartRootMapsOfEvaluationKernelPower
      O π hπ R₀ R M₀ G Chart I h D root root₁ root₂
      bigCell bigCell₁ bigCell₂ cover₁ cover₂ compare₁ compare₂
      hbase₁ hbase₂ compatible torus_smooth
      compareLeftLocalized hcompareLeftLocalized
      compareRightLocalized hcompareRightLocalized
      leftEvaluationKernelPower rightEvaluationKernelPower
  localReductive := localReductive
  reductive_of_effective_quotient_descent :=
    reductive_of_effective_quotient_descent

end QuotientIndexedCoverDescentTheorems

variable (S : QuotientIndexedCoverDescentTheorems
  O π hπ R₀ R M₀ G Chart I h D E)

/- The exact smooth and reductive conclusions for the reduced quotient-indexed
effectivized group. -/
theorem H_RPrime_smooth_reductive :
    E.DescendedAffineGroup.IsSmooth ∧
      S.GlobalIsReductiveAffineGroup E.DescendedAffineGroup :=
  ⟨E.descendedAffineGroup_isSmooth
      O π hπ R₀ R M₀ G Chart I h D
      (S.smoothCover.coordinateSmooth O π hπ R₀ R M₀ G Chart I h D),
    S.reductive_of_effective_quotient_descent S.localReductive⟩

variable [IsLocalRing R]

-- Lean 4.31: structure field universes are no longer inferred; name them.
universe uSHA in
/- The faithfully-flat/strict-henselian descent boundary for the
quotient-indexed reduced global group.  This is indexed by the actual
source group `G.toSourceData` and the constructed global group over `R`. -/
structure StrictHenselianDescentBoundary
    (X : AffineGroupHopf R)
    (IsReductiveR : AffineGroupHopf R → Prop) where
  ambient0Integral : AffineGroupHopf.{_, uSHA} R₀
  closure0 : ambient0Integral.ClosedSubgroup
  genericAmbientEquiv :
    (ambient0Integral.baseChange (R0PiLocalization O π R₀)).Coord ≃ₐc[
      R0PiLocalization O π R₀] G.toSourceData.Ambient0.Coord
  genericIdeal_eq :
    HopfIdeal.map genericAmbientEquiv.toBialgHom
      ((closure0.baseChange (R0PiLocalization O π R₀)).ideal) =
        G.toSourceData.H0Prime.ideal
  globalComparison :
    (closure0.toAffineGroup.baseChange R).Coord ≃ₐc[R] X.Coord
  IsReductive0 : AffineGroupHopf.{_, uSHA} R₀ → Prop
  reductive_of_faithfullyFlat_strictHenselian :
    Module.FaithfullyFlat R₀ R →
      HenselianLocalRing R →
      IsSepClosed (IsLocalRing.ResidueField R) →
      IsReductiveR X → IsReductive0 closure0.toAffineGroup

variable (B : StrictHenselianDescentBoundary O π R₀ R M₀ G
  (H_RPrime O π hπ R₀ R M₀ G Chart I h D E)
  S.GlobalIsReductiveAffineGroup)

/- The source-faithful quotient-indexed corrected-AE.3 conclusion: the
constructed reduced global group over `R` is smooth and reductive, and the
actual closure over `R₀` is reductive after the named strict-henselian descent
step. -/
def CorrectedGlobalConclusion : Prop :=
  E.DescendedAffineGroup.IsSmooth ∧
    S.GlobalIsReductiveAffineGroup E.DescendedAffineGroup ∧
      B.IsReductive0 B.closure0.toAffineGroup

/- Reduced quotient-indexed Vasiu endpoint.  This consumes the checked
quotient-indexed affine-group effectivity package directly, so the local chart
groups remain over the source-correct quotient bases `R/I_i`. -/
@[moonenv_public_endpoint, moonenv_blueprint_endpoint,
  moonenv_source_record
    "Vasiu, Integral canonical models (math/0307098), §4.3.6(3)"
    "corrected AE.3 quotient-indexed reduced global reductive closure"
    "checked paraphrase"]
theorem vasiu_corrected_AE3_reductive_closure_quotientIndexed
    (sourceExtension : StrictHenselianSourceExtension R₀ R)
    (strictLayer : StrictHenselianRLayer R) :
    CorrectedGlobalConclusion O π hπ R₀ R M₀ G Chart I h D E S B := by
  have hshr :
      E.DescendedAffineGroup.IsSmooth ∧
        S.GlobalIsReductiveAffineGroup E.DescendedAffineGroup :=
    H_RPrime_smooth_reductive O π hπ R₀ R M₀ G Chart I h D E S
  refine ⟨hshr.1, hshr.2, ?_⟩
  exact B.reductive_of_faithfullyFlat_strictHenselian
    sourceExtension.faithfullyFlat strictLayer.henselian strictLayer.sepClosed
    hshr.2

/- Reduced quotient-indexed Moonen Claim 5.9.2 interface, with the same
source-faithful conclusion as the Vasiu endpoint. -/
@[moonenv_public_endpoint, moonenv_blueprint_endpoint,
  moonenv_source_record
    "Moonen, Models of Shimura varieties in mixed characteristics, §5"
    "Claim 5.9.2, corrected quotient-indexed reduced-base interface"
    "primary text unavailable"]
theorem moonen_claim_5_9_2_corrected_quotientIndexed
    (sourceExtension : StrictHenselianSourceExtension R₀ R)
    (strictLayer : StrictHenselianRLayer R) :
    CorrectedGlobalConclusion O π hπ R₀ R M₀ G Chart I h D E S B :=
  vasiu_corrected_AE3_reductive_closure_quotientIndexed
    O π hπ R₀ R M₀ G Chart I h D E S B sourceExtension strictLayer

end CorrectedAE3Global.QuotientIndexedReduced

end VasiuICM

#print axioms VasiuICM.CorrectedAE3Global.QuotientIndexedReduced.H_RPrime_smooth_reductive
#print axioms VasiuICM.CorrectedAE3Global.QuotientIndexedReduced.vasiu_corrected_AE3_reductive_closure_quotientIndexed
#print axioms VasiuICM.CorrectedAE3Global.QuotientIndexedReduced.moonen_claim_5_9_2_corrected_quotientIndexed
