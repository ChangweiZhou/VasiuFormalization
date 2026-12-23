import RequestProject.Conditional.AE3RepresentedQuotientRestrictions
import RequestProject.Conditional.AE3QuotientChartInstances

/-!
# Comultiplication on the quotient-indexed represented equalizer

The actual corrected-AE.3 charts live over different quotient bases.  Their
constructed restriction maps preserve the Hopf operations after the necessary
scalar extension (`AE3RepresentedQuotientRestrictions`).  This file works at
the level of the two-chart diagram: it constructs the overlap coordinate and
tensor comparisons and isolates the exact remaining tensor-range statement for
the actual compatible-coordinate ring.
-/

namespace VasiuICM

universe u v w u₂ w₂

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1000000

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

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

local notation "Eᶜ" => D.coordinateEqualizer
local notation "M²" => Eᶜ ⊗[R] Eᶜ
local notation "Sᵒ" => OverlapRing R Chart I D.left D.right
local notation "Bᵒ" => D.overlapGroup.Coord

/- Evaluation on the represented overlap, obtained from the actual left
chart evaluation and the constructed quotient restriction. -/
noncomputable def overlapEvaluation :
    ScalarExtensionAlgHom R Sᵒ Eᶜ Bᵒ
      (overlapQuotient I.ideal D.left D.right) where
  toRingHom :=
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).toRingHom.comp
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r := by
    rw [RingHom.comp_apply, ScalarExtensionAlgHom.commutes,
      ScalarExtensionAlgHom.commutes]
    rfl

/- The canonical ordinary overlap-base change of the global coordinate
equalizer into the represented overlap coordinate ring. -/
noncomputable def overlapCoordinateComparison :
    Sᵒ ⊗[R] Eᶜ →ₐ[Sᵒ] Bᵒ :=
  (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).baseChange
    (overlapQuotient I.ideal D.left D.right) rfl

@[simp]
theorem overlapCoordinateComparison_tmul (r : Sᵒ) (a : Eᶜ) :
    overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D (r ⊗ₜ[R] a) =
      algebraMap Sᵒ Bᵒ r *
        overlapEvaluation O π hπ R₀ R M₀ G Chart I h D a :=
  by
    change ((overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).baseChange
        (overlapQuotient I.ideal D.left D.right) rfl) (r ⊗ₜ[R] a) = _
    rw [ScalarExtensionAlgHom.baseChange_tmul]

/- The canonical ordinary overlap-base change of the global tensor square
into the native tensor square of the represented overlap group. -/
noncomputable def overlapTensorComparison :
    Sᵒ ⊗[R] M² →ₐ[Sᵒ] Bᵒ ⊗[Sᵒ] Bᵒ :=
  (Algebra.TensorProduct.map
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)).comp
  (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ).toAlgHom

@[simp]
theorem overlapTensorComparison_one_tmul (z : M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        ((1 : Sᵒ) ⊗ₜ[R] z) =
      (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      change (Algebra.TensorProduct.map
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D))
          (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ
            ((1 : Sᵒ) ⊗ₜ[R] (a ⊗ₜ[R] b))) = _
      rw [AffineGroupBaseChange.tensorSquareBaseChangeEquiv_tmul,
        Algebra.TensorProduct.map_tmul,
        overlapCoordinateComparison_tmul, overlapCoordinateComparison_tmul]
      simp only [map_one, one_mul, ScalarExtensionAlgHom.tensorMap_tmul]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      change (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D).toRingHom
          ((1 : Sᵒ) ⊗ₜ[R] x + (1 : Sᵒ) ⊗ₜ[R] y) = _
      simpa only [map_add] using! congrArg₂ (.+.) hx hy

@[simp]
theorem overlapTensorComparison_tmul (r : Sᵒ) (z : M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D (r ⊗ₜ[R] z) =
      algebraMap Sᵒ (Bᵒ ⊗[Sᵒ] Bᵒ) r *
        (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
          (overlapQuotient I.ideal D.left D.right) z := by
  rw [show r ⊗ₜ[R] z =
      algebraMap Sᵒ (Sᵒ ⊗[R] M²) r * ((1 : Sᵒ) ⊗ₜ[R] z) by
        -- Mathlib v4.34: plain `simp` no longer closes this.
        erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [Algebra.algebraMap_self, RingHom.id_apply, one_mul]]
  rw [map_mul, AlgHom.commutes, overlapTensorComparison_one_tmul]

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evᶜ" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D
local notation "TEᶜ" => CrossBaseTensorDescent.tensorEvaluation
  Sᶜ Bᶜ Eᶜ qᶜ evᶜ

@[simp]
theorem nativeTensorComparison_tmul' (s : Side) (r : Sᶜ s) (z : M²) :
    nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s (r ⊗ₜ[R] z) =
      algebraMap (Sᶜ s) (Bᶜ s ⊗[Sᶜ s] Bᶜ s) r * TEᶜ s z := by
  rw [show r ⊗ₜ[R] z =
      algebraMap (Sᶜ s) (Sᶜ s ⊗[R] M²) r * ((1 : Sᶜ s) ⊗ₜ[R] z) by
        -- Mathlib v4.34: plain `simp` no longer closes this.
        erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [Algebra.algebraMap_self, RingHom.id_apply, one_mul]]
  rw [map_mul, AlgHom.commutes, nativeTensorComparison_one_tmul]

/- The constructed left restriction becomes an equivalence after scalar
extension to the overlap. -/
theorem quotientRestrictLeft_baseChange_bijective :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).baseChange
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.left) Sᵒ e

/- The overlap coordinate comparison factored through the left component:
first reassociate scalar extension, then base-change the ordinary left chart
comparison, and finally apply the constructed left restriction after base
change to the overlap. -/
noncomputable def overlapCoordinateComparisonViaLeft :
    Sᵒ ⊗[R] Eᶜ →ₐ[Sᵒ] Bᵒ := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let baseChangedChart :
      Sᵒ ⊗[componentBase I.ideal D.left]
          (componentBase I.ideal D.left ⊗[R] Eᶜ) →ₐ[Sᵒ]
        Sᵒ ⊗[componentBase I.ideal D.left] D.leftGroup.Coord :=
    Algebra.TensorProduct.map (AlgHom.id Sᵒ Sᵒ)
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left)
  exact
    ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).baseChange
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl).comp
      (baseChangedChart.comp
        (Algebra.TensorProduct.cancelBaseChange R
          (componentBase I.ideal D.left) Sᵒ Sᵒ Eᶜ).symm.toAlgHom)

theorem overlapCoordinateComparisonViaLeft_eq :
    overlapCoordinateComparisonViaLeft O π hπ R₀ R M₀ G Chart I h D =
      overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hone : ∀ x : Eᶜ,
      nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left
          ((1 : Sᶜ Side.left) ⊗ₜ[R] x) = evᶜ Side.left x := by
    intro x
    rw [nativeCoordinateComparison_tmul, map_one, one_mul]
  apply Algebra.TensorProduct.ext'
  intro r a
  simp [overlapCoordinateComparisonViaLeft, overlapCoordinateComparison,
    overlapEvaluation]
  congr 1
  exact congrArg _ (hone a)

/- Ordinary left-chart coordinate effectivity propagates through the scalar
tower to the actual overlap coordinate comparison. -/
set_option maxHeartbeats 4000000 in
theorem overlapCoordinateComparison_bijective_of_left
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left)) :
    Function.Bijective
      (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← overlapCoordinateComparisonViaLeft_eq]
  unfold overlapCoordinateComparisonViaLeft
  simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom]
  letI : Algebra (Sᶜ Side.left) Sᵒ :=
    OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · exact quotientRestrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h D
  · exact (Algebra.TensorProduct.congr (AlgEquiv.refl : Sᵒ ≃ₐ[Sᵒ] Sᵒ)
      (AlgEquiv.ofBijective _ hleft)).bijective
  · exact (Algebra.TensorProduct.cancelBaseChange R
      (componentBase I.ideal D.left) Sᵒ Sᵒ Eᶜ).symm.bijective

/- Hence the canonical overlap tensor comparison is bijective as well; no
independent overlap injectivity hypothesis is needed. -/
theorem overlapTensorComparison_bijective_of_left
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left)) :
    Function.Bijective
      (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D) := by
  rw [overlapTensorComparison]
  exact
    (Algebra.TensorProduct.map_bijective
      (overlapCoordinateComparison_bijective_of_left
        O π hπ R₀ R M₀ G Chart I h D hleft)
      (overlapCoordinateComparison_bijective_of_left
        O π hπ R₀ R M₀ G Chart I h D hleft)).comp
      (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ).bijective

/- Tensor evaluation on the overlap is the left chart tensor evaluation
followed by the constructed bialgebra restriction. -/
theorem overlapTensorEvaluation_left (z : M²) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).tensorMap
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom
          (TEᶜ Side.left z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      simp only [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul]
      exact (ScalarExtensionAlgHom.tensorMap_tmul _ _ _ _).symm
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

/- The same overlap evaluation is obtained from the right chart, because an
element of the coordinate equalizer is an actually compatible pair. -/
theorem overlapTensorEvaluation_right (z : M²) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (TEᶜ Side.right z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      simp only [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul]
      refine Eq.trans ?_ (ScalarExtensionAlgHom.tensorMap_tmul _ _ _ _).symm
      change
        (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h
            D.left D.right a.1.1) ⊗ₜ[Sᵒ]
          (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h
            D.left D.right b.1.1) =
        (quotientRestrictRight O π hπ R₀ R M₀ G Chart I h
            D.left D.right D.fullOverlap a.1.2) ⊗ₜ[Sᵒ]
          (quotientRestrictRight O π hπ R₀ R M₀ G Chart I h
            D.left D.right D.fullOverlap b.1.2)
      exact congrArg₂ (fun x y => x ⊗ₜ[Sᵒ] y) a.2 b.2
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

/- Naturality of the canonical tensor comparisons along the left quotient
restriction. -/
theorem overlapTensorComparison_left (x :
    componentBase I.ideal D.left ⊗[R] M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        (((TwoIdealQuotientEqualizer.leftToOverlapLinear
          (I.ideal D.left) (I.ideal D.right)).rTensor M²) x) =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).tensorMap
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.left x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r z =>
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom
        ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
          D.left D.right).tensorMap
            (componentToOverlapLeft I.ideal D.left D.right).toRingHom) r
      rw [LinearMap.rTensor_tmul, overlapTensorComparison_tmul,
        nativeTensorComparison_tmul', map_mul, overlapTensorEvaluation_left]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

/- Naturality along the right quotient restriction. -/
theorem overlapTensorComparison_right (x :
    componentBase I.ideal D.right ⊗[R] M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        (((TwoIdealQuotientEqualizer.rightToOverlapLinear
          (I.ideal D.left) (I.ideal D.right)).rTensor M²) x) =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.right x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r z =>
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapRight I.ideal D.left D.right).toRingHom
        ((quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.fullOverlap).tensorMap
            (componentToOverlapRight I.ideal D.left D.right).toRingHom) r
      rw [LinearMap.rTensor_tmul, overlapTensorComparison_tmul,
        nativeTensorComparison_tmul', map_mul, overlapTensorEvaluation_right]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

/- The two native chart comultiplications agree after restriction to the
actual represented overlap.  This is derived from the bialgebra restriction
maps and the defining equalizer equation. -/
theorem restrictedLocalComul_eq (a : Eᶜ) :
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).tensorMap
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal D.left)
          (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h a)) =
      (quotientRestrictRightData O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.fullOverlap).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (Coalgebra.comul (R := componentBase I.ideal D.right)
            (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h a)) := by
  rw [quotientRestrictLeft_comul, quotientRestrictRight_comul]
  exact congrArg (Coalgebra.comul (R := Sᵒ)) a.2

/- Flat Mayer--Vietoris patching now proves the existence half of actual
quotient-indexed comultiplication descent from ordinary coordinate
effectivity on the two charts.  Tensor comparison bijectivity and overlap
injectivity are both derived. -/
theorem comultiplicationInRange_of_flat_nativeComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right)) :
    ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D := by
  have hleftTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D Side.left hleft
  have hrightTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D Side.right hright
  have hoverlap := (overlapTensorComparison_bijective_of_left
    O π hπ R₀ R M₀ G Chart I h D hleft).injective
  intro a
  obtain ⟨x, hx⟩ := hleftTensor.surjective
    (chartComul O π hπ R₀ R M₀ G Chart I h D Side.left
      (evᶜ Side.left a))
  obtain ⟨y, hy⟩ := hrightTensor.surjective
    (chartComul O π hπ R₀ R M₀ G Chart I h D Side.right
      (evᶜ Side.right a))
  have hxy :
      ((TwoIdealQuotientEqualizer.leftToOverlapLinear
        (I.ideal D.left) (I.ideal D.right)).rTensor M²) x =
      ((TwoIdealQuotientEqualizer.rightToOverlapLinear
        (I.ideal D.left) (I.ideal D.right)).rTensor M²) y := by
    apply hoverlap
    rw [overlapTensorComparison_left, overlapTensorComparison_right, hx, hy]
    exact restrictedLocalComul_eq O π hπ R₀ R M₀ G Chart I h D a
  obtain ⟨z, hz⟩ := TwoIdealQuotientEqualizer.flatComponentPair_surjective_of_compatible
    (I.ideal D.left) (I.ideal D.right) M² x y hxy
  refine ⟨z, ?_⟩
  intro s
  cases s with
  | left =>
      have hzx :
          (Ideal.Quotient.mk (I.ideal D.left) 1) ⊗ₜ[R] z = x := by
        have hp := congrArg Prod.fst hz
        simpa only [TwoIdealQuotientEqualizer.flatComponentPair_apply] using! hp
      calc
        TEᶜ Side.left z =
            nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.left
              ((1 : Sᶜ Side.left) ⊗ₜ[R] z) :=
          (nativeTensorComparison_one_tmul
            O π hπ R₀ R M₀ G Chart I h D Side.left z).symm
        _ = nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.left x :=
          congrArg _ hzx
        _ = chartComul O π hπ R₀ R M₀ G Chart I h D Side.left
              (evᶜ Side.left a) := hx
  | right =>
      have hzy :
          (Ideal.Quotient.mk (I.ideal D.right) 1) ⊗ₜ[R] z = y := by
        have hp := congrArg Prod.snd hz
        simpa only [TwoIdealQuotientEqualizer.flatComponentPair_apply] using! hp
      calc
        TEᶜ Side.right z =
            nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.right
              ((1 : Sᶜ Side.right) ⊗ₜ[R] z) :=
          (nativeTensorComparison_one_tmul
            O π hπ R₀ R M₀ G Chart I h D Side.right z).symm
        _ = nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.right y :=
          congrArg _ hzy
        _ = chartComul O π hπ R₀ R M₀ G Chart I h D Side.right
              (evᶜ Side.right a) := hy

/- The local equalizer evaluations already provide the surjective half of the
ordinary chart comparisons.  The range construction therefore only needs
their injective (Milnor base-change) half. -/
theorem comultiplicationInRange_of_flat_nativeInjectiveComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right)) :
    ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D :=
  comultiplicationInRange_of_flat_nativeComparisons
    O π hπ R₀ R M₀ G Chart I h D
    (nativeCoordinateComparison_bijective_of_injective
      O π hπ R₀ R M₀ G Chart I h D Side.left hleft)
    (nativeCoordinateComparison_bijective_of_injective
      O π hπ R₀ R M₀ G Chart I h D Side.right hright)

/- Combining the derived range theorem with the already proved flat
two-chart uniqueness theorem gives full tensor effectivity. -/
theorem tensorEffectivity_of_flat_nativeComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right)) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  tensorEffectivity_of_flat_comparisons
    O π hπ R₀ R M₀ G Chart I h D hleft hright
    (comultiplicationInRange_of_flat_nativeComparisons
      O π hπ R₀ R M₀ G Chart I h D hleft hright)

/- The complete two-chart tensor-effectivity construction with only the
nontrivial injectivity halves of ordinary chart base change as parameters. -/
theorem tensorEffectivity_of_flat_nativeInjectiveComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right)) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  tensorEffectivity_of_flat_injective_comparisons
    O π hπ R₀ R M₀ G Chart I h D hleft hright
    (comultiplicationInRange_of_flat_nativeInjectiveComparisons
      O π hπ R₀ R M₀ G Chart I h D hleft hright)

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

attribute [local instance] leftCoordRAlgebra rightCoordRAlgebra
  overlapCoordRAlgebra leftCoordScalarTower rightCoordScalarTower
  overlapCoordScalarTower

local notation "Eᶜ" => D.coordinateEqualizer
local notation "M²" => Eᶜ ⊗[R] Eᶜ
local notation "Sᵒ" => OverlapRing R Chart I D.left D.right
local notation "Bᵒ" => D.overlapGroup.Coord
local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D
local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D
local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D
local notation "evᶜ" => chartEvaluation O π hπ R₀ R M₀ G Chart I h D
local notation "TEᶜ" => CrossBaseTensorDescent.tensorEvaluation
  Sᶜ Bᶜ Eᶜ qᶜ evᶜ

/- Evaluation on the represented overlap for the reduced route, obtained from
the actual left chart evaluation and the constructed quotient restriction. -/
noncomputable def overlapEvaluation :
    ScalarExtensionAlgHom R Sᵒ Eᶜ Bᵒ
      (overlapQuotient I.ideal D.left D.right) where
  toRingHom :=
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).toRingHom.comp
      (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h).toRingHom
  commutes' r := by
    rw [RingHom.comp_apply, ScalarExtensionAlgHom.commutes,
      ScalarExtensionAlgHom.commutes]
    rfl

/- The canonical ordinary overlap-base change of the reduced global coordinate
equalizer into the represented overlap coordinate ring. -/
noncomputable def overlapCoordinateComparison :
    Sᵒ ⊗[R] Eᶜ →ₐ[Sᵒ] Bᵒ :=
  (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).baseChange
    (overlapQuotient I.ideal D.left D.right) rfl

@[simp]
theorem overlapCoordinateComparison_tmul (r : Sᵒ) (a : Eᶜ) :
    overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D (r ⊗ₜ[R] a) =
      algebraMap Sᵒ Bᵒ r *
        overlapEvaluation O π hπ R₀ R M₀ G Chart I h D a :=
  by
    change ((overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).baseChange
        (overlapQuotient I.ideal D.left D.right) rfl) (r ⊗ₜ[R] a) = _
    rw [ScalarExtensionAlgHom.baseChange_tmul]

/- The canonical ordinary overlap-base change of the reduced global tensor
square into the native tensor square of the represented overlap group. -/
noncomputable def overlapTensorComparison :
    Sᵒ ⊗[R] M² →ₐ[Sᵒ] Bᵒ ⊗[Sᵒ] Bᵒ :=
  (Algebra.TensorProduct.map
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)
    (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)).comp
  (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ).toAlgHom

@[simp]
theorem overlapTensorComparison_one_tmul (z : M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        ((1 : Sᵒ) ⊗ₜ[R] z) =
      (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      change (Algebra.TensorProduct.map
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D)
          (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D))
          (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ
            ((1 : Sᵒ) ⊗ₜ[R] (a ⊗ₜ[R] b))) = _
      rw [AffineGroupBaseChange.tensorSquareBaseChangeEquiv_tmul,
        Algebra.TensorProduct.map_tmul,
        overlapCoordinateComparison_tmul, overlapCoordinateComparison_tmul]
      simp only [map_one, one_mul, ScalarExtensionAlgHom.tensorMap_tmul]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      change (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D).toRingHom
          ((1 : Sᵒ) ⊗ₜ[R] x + (1 : Sᵒ) ⊗ₜ[R] y) = _
      simpa only [map_add] using! congrArg₂ (.+.) hx hy

@[simp]
theorem overlapTensorComparison_tmul (r : Sᵒ) (z : M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D (r ⊗ₜ[R] z) =
      algebraMap Sᵒ (Bᵒ ⊗[Sᵒ] Bᵒ) r *
        (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
          (overlapQuotient I.ideal D.left D.right) z := by
  rw [show r ⊗ₜ[R] z =
      algebraMap Sᵒ (Sᵒ ⊗[R] M²) r * ((1 : Sᵒ) ⊗ₜ[R] z) by
        -- Mathlib v4.34: plain `simp` no longer closes this.
        erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [Algebra.algebraMap_self, RingHom.id_apply, one_mul]]
  rw [map_mul, AlgHom.commutes, overlapTensorComparison_one_tmul]

@[simp]
theorem nativeTensorComparison_tmul' (s : Side) (r : Sᶜ s) (z : M²) :
    nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s (r ⊗ₜ[R] z) =
      algebraMap (Sᶜ s) (Bᶜ s ⊗[Sᶜ s] Bᶜ s) r * TEᶜ s z := by
  rw [show r ⊗ₜ[R] z =
      algebraMap (Sᶜ s) (Sᶜ s ⊗[R] M²) r * ((1 : Sᶜ s) ⊗ₜ[R] z) by
        -- Mathlib v4.34: plain `simp` no longer closes this.
        erw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [Algebra.algebraMap_self, RingHom.id_apply, one_mul]]
  rw [map_mul, AlgHom.commutes, nativeTensorComparison_one_tmul]

/- The constructed left restriction becomes an equivalence after scalar
extension to the overlap. -/
theorem quotientRestrictLeft_baseChange_bijective :
    letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
    Function.Bijective
      ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).baseChange
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl) := by
  let C := AE3RepresentedComponentPiClosure.toComponentClosureData
    O π hπ R₀ R M₀ G Chart I h
  let A := AE3RepresentedComponentPiClosure.commonAmbientData
    O π hπ R₀ R M₀ G Chart I h D.left D.right
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  let e := AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv
    A.leftEquiv
    (LeftPulledGroup O π R₀ R M₀ Chart I G.toSourceData C D.left D.right)
  exact AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionHom_baseChange_bijective
    (C.HLocal D.left) Sᵒ e

/- The overlap coordinate comparison factored through the left component. -/
noncomputable def overlapCoordinateComparisonViaLeft :
    Sᵒ ⊗[R] Eᶜ →ₐ[Sᵒ] Bᵒ := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let baseChangedChart :
      Sᵒ ⊗[componentBase I.ideal D.left]
          (componentBase I.ideal D.left ⊗[R] Eᶜ) →ₐ[Sᵒ]
        Sᵒ ⊗[componentBase I.ideal D.left] D.leftGroup.Coord :=
    Algebra.TensorProduct.map (AlgHom.id Sᵒ Sᵒ)
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left)
  exact
    ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).baseChange
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom rfl).comp
      (baseChangedChart.comp
        (Algebra.TensorProduct.cancelBaseChange R
          (componentBase I.ideal D.left) Sᵒ Sᵒ Eᶜ).symm.toAlgHom)

theorem overlapCoordinateComparisonViaLeft_eq :
    overlapCoordinateComparisonViaLeft O π hπ R₀ R M₀ G Chart I h D =
      overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hone : ∀ x : Eᶜ,
      nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
          QuotientIndexedTwoChartDiagram.Side.left
          ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.left) ⊗ₜ[R] x) =
        evᶜ QuotientIndexedTwoChartDiagram.Side.left x := by
    intro x
    rw [nativeCoordinateComparison_tmul, map_one, one_mul]
  apply Algebra.TensorProduct.ext'
  intro r a
  simp [overlapCoordinateComparisonViaLeft, overlapCoordinateComparison,
    overlapEvaluation]
  congr 1
  exact congrArg _ (hone a)

set_option maxHeartbeats 4000000 in
theorem overlapCoordinateComparison_bijective_of_left
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left)) :
    Function.Bijective
      (overlapCoordinateComparison O π hπ R₀ R M₀ G Chart I h D) := by
  letI := OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  letI : IsScalarTower R (componentBase I.ideal D.left) Sᵒ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← overlapCoordinateComparisonViaLeft_eq]
  unfold overlapCoordinateComparisonViaLeft
  simp only [AlgHom.coe_comp, AlgEquiv.coe_algHom]
  letI : Algebra (Sᶜ QuotientIndexedTwoChartDiagram.Side.left) Sᵒ :=
    OverlapAE3Groups.leftOverlapAlgebra R Chart I D.left D.right
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · exact quotientRestrictLeft_baseChange_bijective O π hπ R₀ R M₀ G Chart I h D
  · exact (Algebra.TensorProduct.congr (AlgEquiv.refl : Sᵒ ≃ₐ[Sᵒ] Sᵒ)
      (AlgEquiv.ofBijective _ hleft)).bijective
  · exact (Algebra.TensorProduct.cancelBaseChange R
      (componentBase I.ideal D.left) Sᵒ Sᵒ Eᶜ).symm.bijective

theorem overlapTensorComparison_bijective_of_left
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left)) :
    Function.Bijective
      (overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D) := by
  rw [overlapTensorComparison]
  exact
    (Algebra.TensorProduct.map_bijective
      (overlapCoordinateComparison_bijective_of_left
        O π hπ R₀ R M₀ G Chart I h D hleft)
      (overlapCoordinateComparison_bijective_of_left
        O π hπ R₀ R M₀ G Chart I h D hleft)).comp
      (AffineGroupBaseChange.tensorSquareBaseChangeEquiv Sᵒ Eᶜ).bijective

theorem overlapTensorEvaluation_left (z : M²) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).tensorMap
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom
          (TEᶜ QuotientIndexedTwoChartDiagram.Side.left z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      simp only [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul]
      exact (ScalarExtensionAlgHom.tensorMap_tmul _ _ _ _).symm
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

theorem overlapTensorEvaluation_right (z : M²) :
    (overlapEvaluation O π hπ R₀ R M₀ G Chart I h D).tensorMap
        (overlapQuotient I.ideal D.left D.right) z =
      (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (TEᶜ QuotientIndexedTwoChartDiagram.Side.right z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul a b =>
      simp only [ScalarExtensionAlgHom.tensorMap_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul]
      refine Eq.trans ?_ (ScalarExtensionAlgHom.tensorMap_tmul _ _ _ _).symm
      change
        (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h
            D.left D.right a.1.1) ⊗ₜ[Sᵒ]
          (quotientRestrictLeft O π hπ R₀ R M₀ G Chart I h
            D.left D.right b.1.1) =
        (quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
            D.left D.right D.reducedOverlap D.thickening a.1.2) ⊗ₜ[Sᵒ]
          (quotientRestrictRightOfReduced O π hπ R₀ R M₀ G Chart I h
            D.left D.right D.reducedOverlap D.thickening b.1.2)
      exact congrArg₂ (fun x y => x ⊗ₜ[Sᵒ] y) a.2 b.2
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

theorem overlapTensorComparison_left (x :
    componentBase I.ideal D.left ⊗[R] M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        (((TwoIdealQuotientEqualizer.leftToOverlapLinear
          (I.ideal D.left) (I.ideal D.right)).rTensor M²) x) =
      (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
        D.left D.right).tensorMap
          (componentToOverlapLeft I.ideal D.left D.right).toRingHom
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
            QuotientIndexedTwoChartDiagram.Side.left x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r z =>
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom
        ((quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
          D.left D.right).tensorMap
            (componentToOverlapLeft I.ideal D.left D.right).toRingHom) r
      rw [LinearMap.rTensor_tmul, overlapTensorComparison_tmul,
        nativeTensorComparison_tmul', map_mul, overlapTensorEvaluation_left]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

theorem overlapTensorComparison_right (x :
    componentBase I.ideal D.right ⊗[R] M²) :
    overlapTensorComparison O π hπ R₀ R M₀ G Chart I h D
        (((TwoIdealQuotientEqualizer.rightToOverlapLinear
          (I.ideal D.left) (I.ideal D.right)).rTensor M²) x) =
      (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
            QuotientIndexedTwoChartDiagram.Side.right x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      (try simp) <;> first
        | exact (map_zero _).trans (map_zero _).symm
        | exact map_zero _
        | rfl
  | tmul r z =>
      have hscalar := ScalarExtensionAlgHom.commutes
        (componentToOverlapRight I.ideal D.left D.right).toRingHom
        ((quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.reducedOverlap D.thickening).tensorMap
            (componentToOverlapRight I.ideal D.left D.right).toRingHom) r
      rw [LinearMap.rTensor_tmul, overlapTensorComparison_tmul,
        nativeTensorComparison_tmul', map_mul, overlapTensorEvaluation_right]
      exact congrArg₂ (· * ·) hscalar.symm rfl
  | add x y hx hy => simpa only [map_add] using! congrArg₂ (.+.) hx hy

/- The two native chart comultiplications agree after restriction to the
actual represented overlap on the reduced route. -/
theorem restrictedLocalComul_eq (a : Eᶜ) :
    (quotientRestrictLeftData O π hπ R₀ R M₀ G Chart I h
      D.left D.right).tensorMap
        (componentToOverlapLeft I.ideal D.left D.right).toRingHom
        (Coalgebra.comul (R := componentBase I.ideal D.left)
          (D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h a)) =
      (quotientRestrictRightDataOfReduced O π hπ R₀ R M₀ G Chart I h
        D.left D.right D.reducedOverlap D.thickening).tensorMap
          (componentToOverlapRight I.ideal D.left D.right).toRingHom
          (Coalgebra.comul (R := componentBase I.ideal D.right)
            (D.evaluateRightData O π hπ R₀ R M₀ G Chart I h a)) := by
  rw [quotientRestrictLeft_comul, quotientRestrictRightOfReduced_comul]
  exact congrArg (Coalgebra.comul (R := Sᵒ)) a.2

/- Flat Mayer--Vietoris patching proves the existence half of reduced
quotient-indexed comultiplication descent from ordinary coordinate
effectivity on the two charts. -/
theorem comultiplicationInRange_of_flat_nativeComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right)) :
    ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D := by
  have hleftTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D QuotientIndexedTwoChartDiagram.Side.left hleft
  have hrightTensor := nativeTensorComparison_bijective_of_coordinate_bijective
    O π hπ R₀ R M₀ G Chart I h D QuotientIndexedTwoChartDiagram.Side.right hright
  have hoverlap := (overlapTensorComparison_bijective_of_left
    O π hπ R₀ R M₀ G Chart I h D hleft).injective
  intro a
  obtain ⟨x, hx⟩ := hleftTensor.surjective
    (chartComul O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.left
      (evᶜ QuotientIndexedTwoChartDiagram.Side.left a))
  obtain ⟨y, hy⟩ := hrightTensor.surjective
    (chartComul O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.right
      (evᶜ QuotientIndexedTwoChartDiagram.Side.right a))
  have hxy :
      ((TwoIdealQuotientEqualizer.leftToOverlapLinear
        (I.ideal D.left) (I.ideal D.right)).rTensor M²) x =
      ((TwoIdealQuotientEqualizer.rightToOverlapLinear
        (I.ideal D.left) (I.ideal D.right)).rTensor M²) y := by
    apply hoverlap
    rw [overlapTensorComparison_left, overlapTensorComparison_right, hx, hy]
    exact restrictedLocalComul_eq O π hπ R₀ R M₀ G Chart I h D a
  obtain ⟨z, hz⟩ := TwoIdealQuotientEqualizer.flatComponentPair_surjective_of_compatible
    (I.ideal D.left) (I.ideal D.right) M² x y hxy
  refine ⟨z, ?_⟩
  intro s
  cases s with
  | left =>
      have hzx :
          (Ideal.Quotient.mk (I.ideal D.left) 1) ⊗ₜ[R] z = x := by
        have hp := congrArg Prod.fst hz
        simpa only [TwoIdealQuotientEqualizer.flatComponentPair_apply] using! hp
      calc
        TEᶜ QuotientIndexedTwoChartDiagram.Side.left z =
            nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.left
              ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.left) ⊗ₜ[R] z) :=
          (nativeTensorComparison_one_tmul
            O π hπ R₀ R M₀ G Chart I h D
            QuotientIndexedTwoChartDiagram.Side.left z).symm
        _ = nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.left x :=
          congrArg _ hzx
        _ = chartComul O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.left
              (evᶜ QuotientIndexedTwoChartDiagram.Side.left a) := hx
  | right =>
      have hzy :
          (Ideal.Quotient.mk (I.ideal D.right) 1) ⊗ₜ[R] z = y := by
        have hp := congrArg Prod.snd hz
        simpa only [TwoIdealQuotientEqualizer.flatComponentPair_apply] using! hp
      calc
        TEᶜ QuotientIndexedTwoChartDiagram.Side.right z =
            nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.right
              ((1 : Sᶜ QuotientIndexedTwoChartDiagram.Side.right) ⊗ₜ[R] z) :=
          (nativeTensorComparison_one_tmul
            O π hπ R₀ R M₀ G Chart I h D
            QuotientIndexedTwoChartDiagram.Side.right z).symm
        _ = nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.right y :=
          congrArg _ hzy
        _ = chartComul O π hπ R₀ R M₀ G Chart I h D
              QuotientIndexedTwoChartDiagram.Side.right
              (evᶜ QuotientIndexedTwoChartDiagram.Side.right a) := hy

/- Combining the derived reduced range theorem with the flat two-chart
uniqueness theorem gives full reduced tensor effectivity. -/
theorem tensorEffectivity_of_flat_nativeComparisons
    [Module.Flat R Eᶜ]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right)) :
    TensorEffectivity O π hπ R₀ R M₀ G Chart I h D :=
  tensorEffectivity_of_flat_comparisons
    O π hπ R₀ R M₀ G Chart I h D hleft hright
    (comultiplicationInRange_of_flat_nativeComparisons
      O π hπ R₀ R M₀ G Chart I h D hleft hright)

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
