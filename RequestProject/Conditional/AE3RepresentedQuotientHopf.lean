import RequestProject.Conditional.AE3RepresentedQuotientFiniteType
import RequestProject.Conditional.AE3RepresentedQuotientComulRange
import RequestProject.Conditional.AE3RepresentedQuotientRestrictions
import RequestProject.Conditional.AE3QuotientHopfLaws

/-!
# The descended represented quotient Hopf algebra

This module assembles the operations already constructed on the actual
two-chart coordinate equalizer.  All compatibility with the overlap is
derived from the constructed bialgebra restriction maps.
-/

namespace VasiuICM

universe u

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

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
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)
variable (D : QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

local notation "Eᶜ" => D.coordinateEqualizer
local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evᶜ" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D
local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evᶜ" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D

/- Counit preservation by the constructed restrictions, with no supplied
overlap equation. -/
theorem restrictionCounitCompatibility :
    RestrictionCounitCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  constructor
  · intro x
    exact (quotientRestrictLeft_counit O π hπ R₀ R M₀ G Chart I h
      D.left D.right x).symm
  · intro x
    exact (quotientRestrictRight_counit O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.fullOverlap x).symm

/- Antipode preservation follows from the bialgebra restriction maps and
the canonical base-change antipode formula. -/
theorem restrictionAntipodeCompatibility :
    RestrictionAntipodeCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  constructor
  · intro x
    exact quotientRestrictLeft_antipode O π hπ R₀ R M₀ G Chart I h
      D.left D.right x
  · intro x
    exact quotientRestrictRight_antipode O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.fullOverlap x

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
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)
variable (D : QuotientIndexedTwoChartReducedDiagram
  O π hπ R₀ R M₀ G Chart I h)

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qC" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evC" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D

/-- The native counit on either quotient chart of the reduced-overlap path. -/
noncomputable def chartCounit : ∀ s : Side, Bᶜ s →ₐ[Sᶜ s] Sᶜ s
  | QuotientIndexedTwoChartDiagram.Side.left => D.leftGroup.counitAlgHom
  | QuotientIndexedTwoChartDiagram.Side.right => D.rightGroup.counitAlgHom

local notation "εᶜ" => chartCounit O π hπ R₀ R M₀ G Chart I h D

/-- The counit on the constructed represented overlap group of the reduced
two-chart diagram. -/
noncomputable def overlapCounit :
    D.overlapGroup.Coord →ₐ[OverlapRing R Chart I D.left D.right]
      OverlapRing R Chart I D.left D.right :=
  D.overlapGroup.counitAlgHom

/-- Preservation of counits by the two constructed restriction maps on the
source-ordered reduced-overlap path. -/
def RestrictionCounitCompatibility : Prop :=
  (∀ x : D.leftGroup.Coord,
    TwoIdealQuotientEqualizer.leftToOverlap
        (I.ideal D.left) (I.ideal D.right)
        (εᶜ QuotientIndexedTwoChartDiagram.Side.left x) =
      overlapCounit O π hπ R₀ R M₀ G Chart I h D
        (D.restrictLeft O π hπ R₀ R M₀ G Chart I h x)) ∧
  (∀ x : D.rightGroup.Coord,
    TwoIdealQuotientEqualizer.rightToOverlap
        (I.ideal D.left) (I.ideal D.right)
        (εᶜ QuotientIndexedTwoChartDiagram.Side.right x) =
      overlapCounit O π hπ R₀ R M₀ G Chart I h D
        (D.restrictRight O π hπ R₀ R M₀ G Chart I h x))

/-- Counit preservation for the reduced-overlap diagram follows from the
bialgebra restriction maps built from reduced big-cell evidence and nilpotent
thickening. -/
theorem restrictionCounitCompatibility :
    RestrictionCounitCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  constructor
  · intro x
    exact (quotientRestrictLeft_counit O π hπ R₀ R M₀ G Chart I h
      D.left D.right x).symm
  · intro x
    exact (quotientRestrictRightOfReduced_counit
      O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.reducedOverlap D.thickening x).symm

/-- The overlap equation needed to descend the native chart counits along the
source-ordered reduced coordinate equalizer. -/
def CounitOverlapCompatibility : Prop :=
  ∀ a : D.coordinateEqualizer,
    TwoIdealQuotientEqualizer.leftToOverlap
        (I.ideal D.left) (I.ideal D.right)
        (εᶜ QuotientIndexedTwoChartDiagram.Side.left
          (evC QuotientIndexedTwoChartDiagram.Side.left a)) =
      TwoIdealQuotientEqualizer.rightToOverlap
        (I.ideal D.left) (I.ideal D.right)
        (εᶜ QuotientIndexedTwoChartDiagram.Side.right
          (evC QuotientIndexedTwoChartDiagram.Side.right a))

/-- Counit compatibility on reduced global coordinates follows from
preservation by the two constructed restriction maps. -/
theorem counitOverlapCompatibility_of_restrictions
    (hr : RestrictionCounitCompatibility O π hπ R₀ R M₀ G Chart I h D) :
    CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  intro a
  rw [hr.1, hr.2]
  exact congrArg (overlapCounit O π hπ R₀ R M₀ G Chart I h D) a.2

variable (hε : CounitOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- The pair of native chart counits as an element of the base equalizer. -/
noncomputable def compatibleCounitPair (a : D.coordinateEqualizer) :
    I.TwoComponentBaseEqualizer D.left D.right :=
  ⟨(εᶜ QuotientIndexedTwoChartDiagram.Side.left
      (evC QuotientIndexedTwoChartDiagram.Side.left a),
    εᶜ QuotientIndexedTwoChartDiagram.Side.right
      (evC QuotientIndexedTwoChartDiagram.Side.right a)), hε a⟩

private noncomputable def leftCounitRingHom :
    D.coordinateEqualizer →+* Sᶜ QuotientIndexedTwoChartDiagram.Side.left :=
  (εᶜ QuotientIndexedTwoChartDiagram.Side.left).toRingHom.comp
    (evC QuotientIndexedTwoChartDiagram.Side.left).toRingHom

private noncomputable def rightCounitRingHom :
    D.coordinateEqualizer →+* Sᶜ QuotientIndexedTwoChartDiagram.Side.right :=
  (εᶜ QuotientIndexedTwoChartDiagram.Side.right).toRingHom.comp
    (evC QuotientIndexedTwoChartDiagram.Side.right).toRingHom

private noncomputable def compatibleCounitPairRingHom :
    D.coordinateEqualizer →+* I.TwoComponentBaseEqualizer D.left D.right where
  toFun := compatibleCounitPair O π hπ R₀ R M₀ G Chart I h D hε
  map_one' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (leftCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_one
    · exact (rightCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_one
  map_mul' a b := by
    apply Subtype.ext
    apply Prod.ext
    · exact (leftCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_mul a b
    · exact (rightCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_mul a b
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact (leftCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_zero
    · exact (rightCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_zero
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · exact (leftCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_add a b
    · exact (rightCounitRingHom O π hπ R₀ R M₀ G Chart I h D).map_add a b

/-- The descended counit for the source-ordered reduced coordinate equalizer. -/
noncomputable def descendedCounitRingHom : D.coordinateEqualizer →+* R :=
  (D.baseEqualizerEquiv O π hπ R₀ R M₀ G Chart I h).symm.toRingHom.comp
    (compatibleCounitPairRingHom O π hπ R₀ R M₀ G Chart I h D hε)

@[simp]
theorem baseEqualizerEquiv_descendedCounitRingHom
    (a : D.coordinateEqualizer) :
    D.baseEqualizerEquiv O π hπ R₀ R M₀ G Chart I h
        (descendedCounitRingHom O π hπ R₀ R M₀ G Chart I h D hε a) =
      compatibleCounitPair O π hπ R₀ R M₀ G Chart I h D hε a := by
  simp [descendedCounitRingHom, compatibleCounitPairRingHom]

/-- The reduced descended counit as an `R`-algebra homomorphism. -/
noncomputable def descendedCounitAlgHom : D.coordinateEqualizer →ₐ[R] R :=
  { descendedCounitRingHom O π hπ R₀ R M₀ G Chart I h D hε with
    commutes' := by
      intro r
      change descendedCounitRingHom O π hπ R₀ R M₀ G Chart I h D hε
          (algebraMap R D.coordinateEqualizer r) = r
      apply (D.baseEqualizerEquiv O π hπ R₀ R M₀ G Chart I h).injective
      rw [baseEqualizerEquiv_descendedCounitRingHom]
      rw [D.baseEqualizerEquiv_apply O π hπ R₀ R M₀ G Chart I h]
      apply Subtype.ext
      apply Prod.ext
      · exact (εᶜ QuotientIndexedTwoChartDiagram.Side.left).commutes
          (qC QuotientIndexedTwoChartDiagram.Side.left r)
      · exact (εᶜ QuotientIndexedTwoChartDiagram.Side.right).commutes
          (qC QuotientIndexedTwoChartDiagram.Side.right r) }

@[simp]
theorem quotient_counit_descendedCounit
    (a : D.coordinateEqualizer) (s : Side) :
    qC s (descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D hε a) =
      εᶜ s (evC s a) := by
  cases s with
  | left =>
      have hp := baseEqualizerEquiv_descendedCounitRingHom
        O π hπ R₀ R M₀ G Chart I h D hε a
      exact congrArg (fun x => x.1.1) hp
  | right =>
      have hp := baseEqualizerEquiv_descendedCounitRingHom
        O π hπ R₀ R M₀ G Chart I h D hε a
      exact congrArg (fun x => x.1.2) hp

/-- The native antipode on either quotient chart of the reduced-overlap path. -/
noncomputable def chartAntipode : ∀ s : Side, Bᶜ s →ₗ[Sᶜ s] Bᶜ s
  | QuotientIndexedTwoChartDiagram.Side.left => D.leftGroup.antipode
  | QuotientIndexedTwoChartDiagram.Side.right => D.rightGroup.antipode

local notation "Sᶜᵃ" => chartAntipode O π hπ R₀ R M₀ G Chart I h D

/-- The antipode on the constructed represented overlap group. -/
noncomputable def overlapAntipode :
    D.overlapGroup.Coord →ₗ[OverlapRing R Chart I D.left D.right]
      D.overlapGroup.Coord :=
  D.overlapGroup.antipode

/-- Preservation of antipodes by the two constructed coordinate restrictions
on the source-ordered reduced-overlap path. -/
def RestrictionAntipodeCompatibility : Prop :=
  (∀ x : D.leftGroup.Coord,
    D.restrictLeft O π hπ R₀ R M₀ G Chart I h
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left x) =
      overlapAntipode O π hπ R₀ R M₀ G Chart I h D
        (D.restrictLeft O π hπ R₀ R M₀ G Chart I h x)) ∧
  (∀ x : D.rightGroup.Coord,
    D.restrictRight O π hπ R₀ R M₀ G Chart I h
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right x) =
      overlapAntipode O π hπ R₀ R M₀ G Chart I h D
        (D.restrictRight O π hπ R₀ R M₀ G Chart I h x))

/-- Antipode preservation for the reduced-overlap diagram follows from the
same source-ordered restriction maps. -/
theorem restrictionAntipodeCompatibility :
    RestrictionAntipodeCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  constructor
  · intro x
    exact quotientRestrictLeft_antipode O π hπ R₀ R M₀ G Chart I h
      D.left D.right x
  · intro x
    exact quotientRestrictRightOfReduced_antipode
      O π hπ R₀ R M₀ G Chart I h
      D.left D.right D.reducedOverlap D.thickening x

/-- The coordinatewise native antipodes preserve the reduced coordinate
equalizer exactly when their two overlap restrictions agree. -/
def AntipodeOverlapCompatibility : Prop :=
  ∀ a : D.coordinateEqualizer,
    D.restrictLeft O π hπ R₀ R M₀ G Chart I h
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left
          (evC QuotientIndexedTwoChartDiagram.Side.left a)) =
      D.restrictRight O π hπ R₀ R M₀ G Chart I h
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right
          (evC QuotientIndexedTwoChartDiagram.Side.right a))

/-- Antipode compatibility on reduced global coordinates follows from
preservation by the two constructed restriction maps. -/
theorem antipodeOverlapCompatibility_of_restrictions
    (hr : RestrictionAntipodeCompatibility O π hπ R₀ R M₀ G Chart I h D) :
    AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D := by
  intro a
  rw [hr.1, hr.2]
  exact congrArg (overlapAntipode O π hπ R₀ R M₀ G Chart I h D) a.2

variable (hS : AntipodeOverlapCompatibility O π hπ R₀ R M₀ G Chart I h D)

/-- The descended antipode on the source-ordered reduced coordinate
equalizer. -/
noncomputable def descendedAntipode :
    D.coordinateEqualizer →ₗ[R] D.coordinateEqualizer where
  toFun a :=
    ⟨(Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left
        (evC QuotientIndexedTwoChartDiagram.Side.left a),
      Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right
        (evC QuotientIndexedTwoChartDiagram.Side.right a)), hS a⟩
  map_add' a b := by
    apply Subtype.ext
    apply Prod.ext
    · exact (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left).map_add _ _
    · exact (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right).map_add _ _
  map_smul' r a := by
    apply Subtype.ext
    apply Prod.ext
    · have hev : evC QuotientIndexedTwoChartDiagram.Side.left (r • a) =
          algebraMap
              (Sᶜ QuotientIndexedTwoChartDiagram.Side.left)
              (Bᶜ QuotientIndexedTwoChartDiagram.Side.left)
              (qC QuotientIndexedTwoChartDiagram.Side.left r) *
            evC QuotientIndexedTwoChartDiagram.Side.left a := by
        change evC QuotientIndexedTwoChartDiagram.Side.left
            (algebraMap R D.coordinateEqualizer r * a) = _
        rw [map_mul, (evC QuotientIndexedTwoChartDiagram.Side.left).commutes]
      change Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left
          (evC QuotientIndexedTwoChartDiagram.Side.left (r • a)) =
        algebraMap
            (Sᶜ QuotientIndexedTwoChartDiagram.Side.left)
            (Bᶜ QuotientIndexedTwoChartDiagram.Side.left)
            (qC QuotientIndexedTwoChartDiagram.Side.left r) *
          Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left
            (evC QuotientIndexedTwoChartDiagram.Side.left a)
      rw [hev]
      simpa only [Algebra.smul_def] using!
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.left).map_smul
          (qC QuotientIndexedTwoChartDiagram.Side.left r)
          (evC QuotientIndexedTwoChartDiagram.Side.left a)
    · have hev : evC QuotientIndexedTwoChartDiagram.Side.right (r • a) =
          algebraMap
              (Sᶜ QuotientIndexedTwoChartDiagram.Side.right)
              (Bᶜ QuotientIndexedTwoChartDiagram.Side.right)
              (qC QuotientIndexedTwoChartDiagram.Side.right r) *
            evC QuotientIndexedTwoChartDiagram.Side.right a := by
        change evC QuotientIndexedTwoChartDiagram.Side.right
            (algebraMap R D.coordinateEqualizer r * a) = _
        rw [map_mul, (evC QuotientIndexedTwoChartDiagram.Side.right).commutes]
      change Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right
          (evC QuotientIndexedTwoChartDiagram.Side.right (r • a)) =
        algebraMap
            (Sᶜ QuotientIndexedTwoChartDiagram.Side.right)
            (Bᶜ QuotientIndexedTwoChartDiagram.Side.right)
            (qC QuotientIndexedTwoChartDiagram.Side.right r) *
          Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right
            (evC QuotientIndexedTwoChartDiagram.Side.right a)
      rw [hev]
      simpa only [Algebra.smul_def] using!
        (Sᶜᵃ QuotientIndexedTwoChartDiagram.Side.right).map_smul
          (qC QuotientIndexedTwoChartDiagram.Side.right r)
          (evC QuotientIndexedTwoChartDiagram.Side.right a)

@[simp]
theorem chartEvaluation_descendedAntipode
    (a : D.coordinateEqualizer) (s : Side) :
    evC s (descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS a) =
      Sᶜᵃ s (evC s a) := by
  cases s <;> rfl

/-- The two reduced chart evaluations are jointly injective because the
coordinate equalizer is a literal subring of their product. -/
theorem chartEvaluations_jointlyInjective
    {a b : D.coordinateEqualizer}
    (hab : ∀ s : Side, evC s a = evC s b) : a = b := by
  apply Subtype.ext
  apply Prod.ext
  · exact hab QuotientIndexedTwoChartDiagram.Side.left
  · exact hab QuotientIndexedTwoChartDiagram.Side.right

/-- Evaluation commutes with multiplication of a global reduced tensor. -/
theorem chartEvaluation_mul_tensor
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    evC s (LinearMap.mul' R D.coordinateEqualizer z) =
      LinearMap.mul' (Sᶜ s) (Bᶜ s)
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (evC s).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.mul'_apply,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.mul'_apply]
      exact (evC s).toRingHom.map_mul a b
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (.+.) hx hy

/-- Evaluation commutes with applying the descended reduced antipode in the
first tensor factor. -/
theorem tensorEvaluation_descendedAntipode_rTensor
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    CrossBaseTensorDescent.tensorEvaluation
        Sᶜ Bᶜ D.coordinateEqualizer qC evC s
        ((descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS).rTensor
          D.coordinateEqualizer z) =
      (Sᶜᵃ s).rTensor (Bᶜ s)
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (CrossBaseTensorDescent.tensorEvaluation
      Sᶜ Bᶜ D.coordinateEqualizer qC evC s).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.rTensor_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        LinearMap.rTensor_tmul]
      exact congrArg₂ (fun x y => x ⊗ₜ[Sᶜ s] y)
        (chartEvaluation_descendedAntipode
          O π hπ R₀ R M₀ G Chart I h D hS a s) rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (.+.) hx hy

/-- Evaluation commutes with applying the descended reduced antipode in the
second tensor factor. -/
theorem tensorEvaluation_descendedAntipode_lTensor
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    CrossBaseTensorDescent.tensorEvaluation
        Sᶜ Bᶜ D.coordinateEqualizer qC evC s
        ((descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS).lTensor
          D.coordinateEqualizer z) =
      (Sᶜᵃ s).lTensor (Bᶜ s)
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (CrossBaseTensorDescent.tensorEvaluation
      Sᶜ Bᶜ D.coordinateEqualizer qC evC s).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.lTensor_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        LinearMap.lTensor_tmul]
      exact congrArg₂ (fun x y => x ⊗ₜ[Sᶜ s] y) rfl
        (chartEvaluation_descendedAntipode
          O π hπ R₀ R M₀ G Chart I h D hS b s)
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (.+.) hx hy

/-- The right antipode identity for the reduced descended operations. -/
theorem descended_mul_antipode_rTensor_comul_apply
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)
    (a : D.coordinateEqualizer) :
    LinearMap.mul' R D.coordinateEqualizer
        ((descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS).rTensor
          D.coordinateEqualizer
          (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a)) =
      algebraMap R D.coordinateEqualizer
        (descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D hε a) := by
  apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
  intro s
  rw [chartEvaluation_mul_tensor,
    tensorEvaluation_descendedAntipode_rTensor,
    tensorEvaluation_descendedComulAlgHom]
  have hlocal :
      LinearMap.mul' (Sᶜ s) (Bᶜ s)
          ((Sᶜᵃ s).rTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a))) =
        algebraMap (Sᶜ s) (Bᶜ s) (εᶜ s (evC s a)) := by
    cases s with
    | left =>
        simpa only [chartBase, chartCoord, chartComul, chartAntipode,
          chartCounit, AffineGroupHopf.comulAlgHom, AffineGroupHopf.antipode,
          AffineGroupHopf.counitAlgHom] using!
            LinearMap.congr_fun (D.leftGroup.mul_antipode_rTensor_comul)
              (evC QuotientIndexedTwoChartDiagram.Side.left a)
    | right =>
        simpa only [chartBase, chartCoord, chartComul, chartAntipode,
          chartCounit, AffineGroupHopf.comulAlgHom, AffineGroupHopf.antipode,
          AffineGroupHopf.counitAlgHom] using!
            LinearMap.congr_fun (D.rightGroup.mul_antipode_rTensor_comul)
              (evC QuotientIndexedTwoChartDiagram.Side.right a)
  rw [hlocal, (evC s).commutes,
    quotient_counit_descendedCounit]

/-- The left antipode identity for the reduced descended operations. -/
theorem descended_mul_antipode_lTensor_comul_apply
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)
    (a : D.coordinateEqualizer) :
    LinearMap.mul' R D.coordinateEqualizer
        ((descendedAntipode O π hπ R₀ R M₀ G Chart I h D hS).lTensor
          D.coordinateEqualizer
          (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a)) =
      algebraMap R D.coordinateEqualizer
        (descendedCounitAlgHom O π hπ R₀ R M₀ G Chart I h D hε a) := by
  apply chartEvaluations_jointlyInjective O π hπ R₀ R M₀ G Chart I h D
  intro s
  rw [chartEvaluation_mul_tensor,
    tensorEvaluation_descendedAntipode_lTensor,
    tensorEvaluation_descendedComulAlgHom]
  have hlocal :
      LinearMap.mul' (Sᶜ s) (Bᶜ s)
          ((Sᶜᵃ s).lTensor (Bᶜ s)
            (chartComul O π hπ R₀ R M₀ G Chart I h D s (evC s a))) =
        algebraMap (Sᶜ s) (Bᶜ s) (εᶜ s (evC s a)) := by
    cases s with
    | left =>
        simpa only [chartBase, chartCoord, chartComul, chartAntipode,
          chartCounit, AffineGroupHopf.comulAlgHom, AffineGroupHopf.antipode,
          AffineGroupHopf.counitAlgHom] using!
            LinearMap.congr_fun (D.leftGroup.mul_antipode_lTensor_comul)
              (evC QuotientIndexedTwoChartDiagram.Side.left a)
    | right =>
        simpa only [chartBase, chartCoord, chartComul, chartAntipode,
          chartCounit, AffineGroupHopf.comulAlgHom, AffineGroupHopf.antipode,
          AffineGroupHopf.counitAlgHom] using!
            LinearMap.congr_fun (D.rightGroup.mul_antipode_lTensor_comul)
              (evC QuotientIndexedTwoChartDiagram.Side.right a)
  rw [hlocal, (evC s).commutes,
    quotient_counit_descendedCounit]

/-! ## Reduced coassociativity via native right-associated triple tensors -/

/-- Evaluation of the right-associated global tensor cube in the native
right-associated tensor cube of a reduced-path quotient chart. -/
noncomputable def rightTripleEvaluation (s : Side) :
    ScalarExtensionAlgHom R (Sᶜ s)
      (D.coordinateEqualizer ⊗[R]
        (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))
      (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)) (qC s) := by
  let targetMap : R →+* Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s) :=
    (algebraMap (Sᶜ s) (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s))).comp (qC s)
  letI : Algebra R (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)) :=
    @RingHom.toAlgebra R
      (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)) _ _ targetMap
  let left : D.coordinateEqualizer →ₐ[R]
      Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s) :=
    { toRingHom :=
        (Algebra.TensorProduct.includeLeft : Bᶜ s →ₐ[Sᶜ s]
          Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)).toRingHom.comp
            (evC s).toRingHom
      commutes' := fun r => by
        change (Algebra.TensorProduct.includeLeft : Bᶜ s →ₐ[Sᶜ s]
          Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s))
            (evC s (algebraMap R D.coordinateEqualizer r)) =
          algebraMap (Sᶜ s) (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)) (qC s r)
        rw [(evC s).commutes]
        exact (Algebra.TensorProduct.includeLeft : Bᶜ s →ₐ[Sᶜ s]
          Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)).commutes (qC s r) }
  let right : (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) →ₐ[R]
      Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s) :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight :
          (Bᶜ s ⊗[Sᶜ s] Bᶜ s) →ₐ[Sᶜ s]
            Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)).toRingHom.comp
          (CrossBaseTensorDescent.tensorEvaluation
            Sᶜ Bᶜ D.coordinateEqualizer qC evC s).toRingHom
      commutes' := fun r => by
        change (Algebra.TensorProduct.includeRight :
          (Bᶜ s ⊗[Sᶜ s] Bᶜ s) →ₐ[Sᶜ s]
            Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s))
            (CrossBaseTensorDescent.tensorEvaluation
              Sᶜ Bᶜ D.coordinateEqualizer qC evC s
                (algebraMap R (D.coordinateEqualizer ⊗[R]
                  D.coordinateEqualizer) r)) =
          algebraMap (Sᶜ s) (Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)) (qC s r)
        rw [ScalarExtensionAlgHom.commutes]
        exact (Algebra.TensorProduct.includeRight :
          (Bᶜ s ⊗[Sᶜ s] Bᶜ s) →ₐ[Sᶜ s]
            Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s)).commutes (qC s r) }
  let lift := Algebra.TensorProduct.lift left right (fun x y => mul_comm (left x) (right y))
  exact { toRingHom := lift.toRingHom, commutes' := fun r => lift.commutes r }

@[simp]
theorem rightTripleEvaluation_tmul
    (s : Side) (a : D.coordinateEqualizer)
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s (a ⊗ₜ[R] z) =
      evC s a ⊗ₜ[Sᶜ s]
        CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s z := by
  simp [rightTripleEvaluation]

/-- The canonical additive comparison from ordinary quotient-base tensoring
of the right-associated cube to the native reduced chart cube. -/
noncomputable def nativeRightTripleComparisonAdd (s : Side) :
    (Sᶜ s ⊗[R] (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))) →+
      Bᶜ s ⊗[Sᶜ s] (Bᶜ s ⊗[Sᶜ s] Bᶜ s) := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (Sᶜ s) D.coordinateEqualizer
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)
  let distributeInner := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (Sᶜ s) D.coordinateEqualizer D.coordinateEqualizer
  let f := (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s).toLinearMap
  let mapInner := TensorProduct.map f f
  let mapCube := TensorProduct.map f mapInner
  exact (mapCube.comp
    ((TensorProduct.congr (LinearEquiv.refl (Sᶜ s) (Sᶜ s ⊗[R] D.coordinateEqualizer))
      distributeInner).toLinearMap.comp distribute.toLinearMap)).toAddMonoidHom

set_option maxHeartbeats 3000000 in
@[simp]
theorem nativeRightTripleComparisonAdd_tmul
    (s : Side) (t : Sᶜ s)
    (z : D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) :
    nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D s
        (t ⊗ₜ[R] z) =
      t • rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
          simp [nativeRightTripleComparisonAdd, rightTripleEvaluation,
            TensorProduct.AlgebraTensorModule.distribBaseChange,
            TensorProduct.AlgebraTensorModule.cancelBaseChange]
          have ha := nativeCoordinateComparison_tmul
            O π hπ R₀ R M₀ G Chart I h D s t a
          have hb := nativeCoordinateComparison_tmul
            O π hπ R₀ R M₀ G Chart I h D s (1 : Sᶜ s) b
          have hc := nativeCoordinateComparison_tmul
            O π hπ R₀ R M₀ G Chart I h D s (1 : Sᶜ s) c
          calc
            _ = (algebraMap (Sᶜ s) (Bᶜ s) t * evC s a) ⊗ₜ[Sᶜ s]
                ((algebraMap (Sᶜ s) (Bᶜ s) 1 * evC s b) ⊗ₜ[Sᶜ s]
                  (algebraMap (Sᶜ s) (Bᶜ s) 1 * evC s c)) :=
              congrArg₂ (fun x y => x ⊗ₜ[Sᶜ s] y) ha
                (congrArg₂ (fun x y => x ⊗ₜ[Sᶜ s] y) hb hc)
            _ = _ := by
              rw [map_one, one_mul, one_mul, ← Algebra.smul_def t (evC s a)]
              exact (TensorProduct.smul_tmul' t (evC s a)
                (evC s b ⊗ₜ[Sᶜ s] evC s c)).symm
      | add x y hx hy =>
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
            map_add, map_add, smul_add]
          rw [hx, hy]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, smul_add]
      rw [hx, hy]

@[simp]
theorem nativeRightTripleComparisonAdd_one_tmul
    (s : Side)
    (z : D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) :
    nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D s
        ((1 : Sᶜ s) ⊗ₜ[R] z) =
      rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s z := by
  rw [nativeRightTripleComparisonAdd_tmul, one_smul]

/-- Bijectivity of a reduced chart's coordinate comparison propagates through
the right-associated tensor cube and canonical base-change distribution
equivalences. -/
theorem nativeRightTripleComparisonAdd_bijective
    (s : Side)
    (hs : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Bijective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D s) := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (Sᶜ s) D.coordinateEqualizer
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)
  let distributeInner := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (Sᶜ s) D.coordinateEqualizer D.coordinateEqualizer
  let f := (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s).toLinearMap
  let mapInner := TensorProduct.map f f
  let mapCube := TensorProduct.map f mapInner
  change Function.Bijective
    (mapCube.comp
      ((TensorProduct.congr (LinearEquiv.refl (Sᶜ s) (Sᶜ s ⊗[R] D.coordinateEqualizer))
        distributeInner).toLinearMap.comp distribute.toLinearMap))
  exact (TensorProduct.map_bijective hs
    (TensorProduct.map_bijective hs hs)).comp
      ((distribute.trans
        (TensorProduct.congr
          (LinearEquiv.refl (Sᶜ s) (Sᶜ s ⊗[R] D.coordinateEqualizer))
          distributeInner)).bijective)

/-- Two-ideal flatness turns injectivity of the two canonical additive
comparisons into joint injectivity of native reduced triple evaluation. -/
theorem rightTripleEvaluations_jointlyInjective_of_twoIdeal_flat
    [Module.Flat R (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))]
    (hleft : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right))
    {z w : D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)}
    (hzw : ∀ s : Side,
      rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s z =
        rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s w) : z = w := by
  apply TwoIdealQuotientEqualizer.flatComponentPair_injective
    (I.ideal D.left) (I.ideal D.right)
    (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))
    (I.selected_inf_eq_bot D.left D.right D.exhaustive)
  rw [TwoIdealQuotientEqualizer.flatComponentPair_apply,
    TwoIdealQuotientEqualizer.flatComponentPair_apply]
  apply Prod.ext
  · apply hleft
    change nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left
          ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.left) ⊗ₜ[R] z) =
      nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left
          ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.left) ⊗ₜ[R] w)
    rw [nativeRightTripleComparisonAdd_one_tmul,
      nativeRightTripleComparisonAdd_one_tmul]
    exact hzw QuotientIndexedTwoChartDiagram.Side.left
  · apply hright
    change nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right
          ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.right) ⊗ₜ[R] z) =
      nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.right
          ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.right) ⊗ₜ[R] w)
    rw [nativeRightTripleComparisonAdd_one_tmul,
      nativeRightTripleComparisonAdd_one_tmul]
    exact hzw QuotientIndexedTwoChartDiagram.Side.right

/-- Triple evaluation of reduced comultiplication in the second tensor
factor. -/
theorem rightTripleEvaluation_lTensor_descendedComul
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s
        ((descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ).toLinearMap.lTensor
          D.coordinateEqualizer z) =
      (chartComul O π hπ R₀ R M₀ G Chart I h D s).toLinearMap.lTensor (Bᶜ s)
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, rightTripleEvaluation_tmul]
      change evC s a ⊗ₜ[Sᶜ s]
          CrossBaseTensorDescent.tensorEvaluation
            Sᶜ Bᶜ D.coordinateEqualizer qC evC s
            (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ b) = _
      rw [tensorEvaluation_descendedComulAlgHom,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        LinearMap.lTensor_tmul]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (.+.) hx hy

/-- Compatibility of reduced right-associated triple evaluation with
reassociating a pure tensor whose left factor already lies in the tensor
square. -/
theorem rightTripleEvaluation_assoc_tmul
    (x : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)
    (b : D.coordinateEqualizer) (s : Side) :
    rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s
        (TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
          D.coordinateEqualizer (x ⊗ₜ[R] b)) =
      TensorProduct.assoc (Sᶜ s) (Bᶜ s) (Bᶜ s) (Bᶜ s)
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s x ⊗ₜ[Sᶜ s] evC s b) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a c =>
      rw [TensorProduct.assoc_tmul, rightTripleEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        TensorProduct.assoc_tmul]
  | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add,
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qC evC s).toRingHom.map_add,
        TensorProduct.add_tmul, map_add]
      exact congrArg₂ (.+.) hx hy

/-- Triple evaluation of reduced comultiplication in the first tensor factor,
followed by the canonical associator. -/
theorem rightTripleEvaluation_assoc_rTensor_descendedComul
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)
    (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) (s : Side) :
    rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s
        (TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
          D.coordinateEqualizer
          ((descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ).toLinearMap.rTensor
            D.coordinateEqualizer z)) =
      TensorProduct.assoc (Sᶜ s) (Bᶜ s) (Bᶜ s) (Bᶜ s)
        ((chartComul O π hπ R₀ R M₀ G Chart I h D s).toLinearMap.rTensor (Bᶜ s)
          (CrossBaseTensorDescent.tensorEvaluation
            Sᶜ Bᶜ D.coordinateEqualizer qC evC s z)) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (rightTripleEvaluation O π hπ R₀ R M₀ G Chart I h D s).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, rightTripleEvaluation_assoc_tmul]
      change TensorProduct.assoc (Sᶜ s) (Bᶜ s) (Bᶜ s) (Bᶜ s)
          (CrossBaseTensorDescent.tensorEvaluation
            Sᶜ Bᶜ D.coordinateEqualizer qC evC s
              (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a) ⊗ₜ[Sᶜ s]
            evC s b) = _
      rw [tensorEvaluation_descendedComulAlgHom,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        LinearMap.rTensor_tmul]
      rfl
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add]
      exact congrArg₂ (.+.) hx hy

/-- Coassociativity of the reduced descended comultiplication, with the
comparison-injectivity boundary explicit. -/
theorem descendedComul_coassoc
    (hΔ : TensorEffectivity O π hπ R₀ R M₀ G Chart I h D)
    [Module.Flat R (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer))]
    (hleft : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Injective
      (nativeRightTripleComparisonAdd O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right))
    (a : D.coordinateEqualizer) :
    TensorProduct.assoc R D.coordinateEqualizer D.coordinateEqualizer
        D.coordinateEqualizer
        ((descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ).toLinearMap.rTensor
          D.coordinateEqualizer
          (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a)) =
      (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ).toLinearMap.lTensor
        D.coordinateEqualizer
        (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a) := by
  apply rightTripleEvaluations_jointlyInjective_of_twoIdeal_flat
    O π hπ R₀ R M₀ G Chart I h D hleft hright
  intro s
  rw [rightTripleEvaluation_assoc_rTensor_descendedComul,
    rightTripleEvaluation_lTensor_descendedComul]
  rw [tensorEvaluation_descendedComulAlgHom]
  cases s with
  | left =>
      simpa only [chartBase, chartCoord, chartComul,
        AffineGroupHopf.comulAlgHom, Bialgebra.comulAlgHom] using!
        (Coalgebra.coassoc_apply
          (R := componentBase I.ideal D.left)
          (A := D.leftGroup.Coord)
          (evC QuotientIndexedTwoChartDiagram.Side.left a))
  | right =>
      simpa only [chartBase, chartCoord, chartComul,
        AffineGroupHopf.comulAlgHom, Bialgebra.comulAlgHom] using!
        (Coalgebra.coassoc_apply
          (R := componentBase I.ideal D.right)
          (A := D.rightGroup.Coord)
          (evC QuotientIndexedTwoChartDiagram.Side.right a))

/-- Flatness of the reduced coordinate algebra propagates functorially to
the right-associated tensor cube used by coassociativity. -/
theorem rightTensorCube_flat
    [Module.Flat R D.coordinateEqualizer] :
    Module.Flat R (D.coordinateEqualizer ⊗[R]
      (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer)) := by
  infer_instance

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
