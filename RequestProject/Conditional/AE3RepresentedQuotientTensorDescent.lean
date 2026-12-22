import RequestProject.Conditional.AE3RepresentedQuotientAmalgam
import RequestProject.Conditional.AE3TensorEqualizerHopfDescent

/-!
# Native tensor descent for the represented quotient diagram

This module connects the honest two-chart quotient-indexed coordinate
equalizer to the cross-base tensor-lift construction.  Each chart retains its
actual base `R/I_i`; no common-base local Hopf algebra is introduced.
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
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i,
  AE3RepresentedComponentPiClosure.HasHopfClosure
    O π hπ R₀ R M₀ G Chart I i)
variable (D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartDiagram
  O π hπ R₀ R M₀ G Chart I h)

/-- The two actual quotient charts. -/
inductive Side
  | left
  | right
  deriving DecidableEq

/-- The native base ring of each chart. -/
def chartBase : Side → Type u
  | .left => componentBase I.ideal D.left
  | .right => componentBase I.ideal D.right

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D

noncomputable instance chartBaseCommRing (s : Side) :
    CommRing (Sᶜ s) := by
  cases s <;> simp only [chartBase] <;> infer_instance

noncomputable instance chartBaseAlgebra (s : Side) : Algebra R (Sᶜ s) := by
  cases s <;> simp only [chartBase] <;> infer_instance

/-- The native coordinate algebra on each chart. -/
noncomputable def chartCoord : (s : Side) → Type u
  | .left => D.leftGroup.Coord
  | .right => D.rightGroup.Coord

local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D

noncomputable instance chartCoordCommRing (s : Side) :
    CommRing (Bᶜ s) := by
  cases s <;> simp only [chartCoord] <;> infer_instance

noncomputable instance chartCoordAlgebra (s : Side) :
    Algebra (Sᶜ s) (Bᶜ s) := by
  cases s <;> simp only [chartBase, chartCoord] <;> infer_instance

/-- The quotient map from the global base to each chart base. -/
noncomputable def chartBaseMap :
    ∀ s : Side, R →+* Sᶜ s
  | .left => componentQuotient I.ideal D.left
  | .right => componentQuotient I.ideal D.right

local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D

/-- The two constructed evaluations of the coordinate equalizer. -/
noncomputable def chartEvaluation : ∀ s : Side,
    ScalarExtensionAlgHom R (Sᶜ s)
      D.coordinateEqualizer
      (Bᶜ s) (qᶜ s)
  | .left => D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
  | .right => D.evaluateRightData O π hπ R₀ R M₀ G Chart I h

local notation "evᶜ" =>
  chartEvaluation O π hπ R₀ R M₀ G Chart I h D

/-- The actual Hopf comultiplication on each native chart coordinate ring. -/
noncomputable def chartComul : ∀ s : Side,
    Bᶜ s →ₐ[Sᶜ s] Bᶜ s ⊗[Sᶜ s] Bᶜ s
  | .left => D.leftGroup.comulAlgHom
  | .right => D.rightGroup.comulAlgHom

local notation "Δᶜ" => chartComul O π hπ R₀ R M₀ G Chart I h D

/-- The exact remaining tensor-effectivity statement for the constructed
represented quotient diagram. -/
abbrev TensorEffectivity : Prop :=
  CrossBaseTensorDescent.Effectivity
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ

local notation "Effᶜ" =>
  TensorEffectivity O π hπ R₀ R M₀ G Chart I h D

local notation "TEᶜ" =>
  CrossBaseTensorDescent.tensorEvaluation
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ

theorem chartBaseMap_eq_algebraMap (s : Side) :
    qᶜ s = algebraMap R (Sᶜ s) := by
  cases s <;> rfl

/-- The canonical chart map obtained by base-changing the global coordinate
equalizer along the actual quotient map. -/
noncomputable def nativeCoordinateComparison (s : Side) :
    Sᶜ s ⊗[R] D.coordinateEqualizer →ₐ[Sᶜ s] Bᶜ s :=
  (evᶜ s).baseChange (qᶜ s)
    (chartBaseMap_eq_algebraMap O π hπ R₀ R M₀ G Chart I h D s)

@[simp]
theorem nativeCoordinateComparison_tmul
    (s : Side) (r : Sᶜ s) (a : D.coordinateEqualizer) :
    nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s
        (r ⊗ₜ[R] a) = algebraMap (Sᶜ s) (Bᶜ s) r * evᶜ s a :=
  by
    rw [nativeCoordinateComparison, ScalarExtensionAlgHom.baseChange_tmul]

/-- Each ordinary chart comparison is surjective because the constructed
equalizer evaluation is surjective on that chart.  Thus only injectivity is a
remaining chartwise base-change obligation. -/
theorem nativeCoordinateComparison_surjective (s : Side) :
    Function.Surjective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s) := by
  intro b
  cases s with
  | left =>
      obtain ⟨c, hc⟩ :=
        AE3RepresentedComponentPiClosure.quotientRestrictRight_surjective
          O π hπ R₀ R M₀ G Chart I h
          D.left D.right D.fullOverlap
          (D.restrictLeft O π hπ R₀ R M₀ G Chart I h b)
      let a : D.coordinateEqualizer := ⟨(b, c), hc.symm⟩
      refine ⟨(1 : Sᶜ Side.left) ⊗ₜ[R] a, ?_⟩
      simpa [a] using!
        (nativeCoordinateComparison_tmul O π hπ R₀ R M₀ G Chart I h D
          Side.left (1 : Sᶜ Side.left) a)
  | right =>
      obtain ⟨a₀, ha₀⟩ :=
        AE3RepresentedComponentPiClosure.quotientRestrictLeft_surjective
          O π hπ R₀ R M₀ G Chart I h
          D.left D.right
          (D.restrictRight O π hπ R₀ R M₀ G Chart I h b)
      let a : D.coordinateEqualizer := ⟨(a₀, b), ha₀⟩
      refine ⟨(1 : Sᶜ Side.right) ⊗ₜ[R] a, ?_⟩
      simpa [a] using!
        (nativeCoordinateComparison_tmul O π hπ R₀ R M₀ G Chart I h D
          Side.right (1 : Sᶜ Side.right) a)

/-- The ordinary chart comparison is bijective as soon as its nontrivial
injectivity half is known. -/
theorem nativeCoordinateComparison_bijective_of_injective
    (s : Side)
    (hs : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s) :=
  ⟨hs, nativeCoordinateComparison_surjective O π hπ R₀ R M₀ G Chart I h D s⟩

/-- The canonical comparison from ordinary quotient base change of the
global tensor square to the native tensor square on a chart. -/
noncomputable def nativeTensorComparison (s : Side) :
    Sᶜ s ⊗[R] (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) →ₐ[Sᶜ s]
      Bᶜ s ⊗[Sᶜ s] Bᶜ s :=
  (Algebra.TensorProduct.map
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)).comp
  (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
    (Sᶜ s) D.coordinateEqualizer).toAlgHom

@[simp]
theorem nativeTensorComparison_one_tmul
    (s : Side) (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s
      ((1 : Sᶜ s) ⊗ₜ[R] z) = TEᶜ s z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [TensorProduct.tmul_zero]
      exact (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).map_zero.trans
        (TEᶜ s).toRingHom.map_zero.symm
  | tmul a b =>
      change (Algebra.TensorProduct.map
          (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
          (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s))
          (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
            (Sᶜ s) D.coordinateEqualizer
            ((1 : Sᶜ s) ⊗ₜ[R] (a ⊗ₜ[R] b))) =
        (TEᶜ s).toRingHom (a ⊗ₜ[R] b)
      rw [AffineGroupBaseChange.tensorSquareBaseChangeEquiv_tmul,
        Algebra.TensorProduct.map_tmul]
      rw [nativeCoordinateComparison_tmul, nativeCoordinateComparison_tmul]
      simp [CrossBaseTensorDescent.tensorEvaluation]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      change (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).toRingHom
          ((1 : Sᶜ s) ⊗ₜ[R] x + (1 : Sᶜ s) ⊗ₜ[R] y) =
        (TEᶜ s).toRingHom (x + y)
      calc
        _ = (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s)
              ((1 : Sᶜ s) ⊗ₜ[R] x) +
            (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s)
              ((1 : Sᶜ s) ⊗ₜ[R] y) :=
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).toRingHom.map_add _ _
        _ = (TEᶜ s).toRingHom x + (TEᶜ s).toRingHom y := congrArg₂ (.+.) hx hy
        _ = _ := ((TEᶜ s).toRingHom.map_add x y).symm

/-- Ordinary chartwise base-change bijectivity implies injectivity of the
native tensor comparison; callers no longer need to supply a tensor-level
comparison theorem. -/
theorem nativeTensorComparison_injective_of_coordinate_bijective
    (s : Side)
    (hs : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Injective
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s) := by
  rw [nativeTensorComparison]
  exact (Algebra.TensorProduct.map_bijective hs hs).injective.comp
    (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
      (Sᶜ s) D.coordinateEqualizer).injective

/-- In fact the same factorization gives bijectivity of the native tensor
comparison whenever the ordinary chart comparison is bijective. -/
theorem nativeTensorComparison_bijective_of_coordinate_bijective
    (s : Side)
    (hs : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Bijective
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s) := by
  rw [nativeTensorComparison]
  exact (Algebra.TensorProduct.map_bijective hs hs).comp
    (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
      (Sᶜ s) D.coordinateEqualizer).bijective

/-- Existence of the coordinatewise comultiplication lift for this actual
two-chart diagram. -/
abbrev ComultiplicationInRange : Prop :=
  CrossBaseTensorDescent.ComultiplicationInRange
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ

/-- Flatness, the source-derived intersection equation, and the two concrete
native-chart comparison maps reduce tensor effectivity to the range theorem.
There is no separate joint-injectivity input. -/
theorem tensorEffectivity_of_flat_comparisons
    [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right))
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    Effᶜ :=
  CrossBaseTensorDescent.effectivity_of_inRange_of_twoIdeal_flat
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ
    (I.ideal D.left) (I.ideal D.right)
    (I.selected_inf_eq_bot D.left D.right D.exhaustive)
    Side.left Side.right
    (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.left).toAddMonoidHom
    (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D Side.right).toAddMonoidHom
    (nativeTensorComparison_injective_of_coordinate_bijective
      O π hπ R₀ R M₀ G Chart I h D Side.left hleft)
    (nativeTensorComparison_injective_of_coordinate_bijective
      O π hπ R₀ R M₀ G Chart I h D Side.right hright)
    (fun z => (nativeTensorComparison_one_tmul
      O π hπ R₀ R M₀ G Chart I h D Side.left z).symm)
    (fun z => (nativeTensorComparison_one_tmul
      O π hπ R₀ R M₀ G Chart I h D Side.right z).symm)
    hrange

/-- The quotient-indexed tensor effectivity criterion with the redundant
surjectivity hypotheses on chart comparison maps discharged constructively. -/
theorem tensorEffectivity_of_flat_injective_comparisons
    [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.left))
    (hright : Function.Injective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D Side.right))
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    Effᶜ :=
  tensorEffectivity_of_flat_comparisons O π hπ R₀ R M₀ G Chart I h D
    (nativeCoordinateComparison_bijective_of_injective
      O π hπ R₀ R M₀ G Chart I h D Side.left hleft)
    (nativeCoordinateComparison_bijective_of_injective
      O π hπ R₀ R M₀ G Chart I h D Side.right hright)
    hrange

/-- The descended comultiplication is constructed from native tensor
effectivity; no Hopf structure on the equalizer is an argument. -/
noncomputable def descendedComulAlgHom (hΔ : Effᶜ) :
    D.coordinateEqualizer →ₐ[R]
      D.coordinateEqualizer ⊗[R] D.coordinateEqualizer :=
  CrossBaseTensorDescent.liftAlgHom
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ hΔ

@[simp]
theorem tensorEvaluation_descendedComulAlgHom
    (hΔ : Effᶜ)
    (a : D.coordinateEqualizer) (s : Side) :
    CrossBaseTensorDescent.tensorEvaluation
        Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s
        (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a) =
      Δᶜ s (evᶜ s a) :=
  CrossBaseTensorDescent.evaluation_liftAlgHom
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ hΔ a s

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

abbrev Side := QuotientIndexedTwoChartDiagram.Side

/-- The two actual quotient charts for the source-ordered reduced diagram. -/
def chartBase : Side → Type u
  | .left => componentBase I.ideal D.left
  | .right => componentBase I.ideal D.right

local notation "Sᶜ" => chartBase O π hπ R₀ R M₀ G Chart I h D

noncomputable instance chartBaseCommRing (s : Side) :
    CommRing (Sᶜ s) := by
  cases s <;> simp only [chartBase] <;> infer_instance

noncomputable instance chartBaseAlgebra (s : Side) : Algebra R (Sᶜ s) := by
  cases s <;> simp only [chartBase] <;> infer_instance

/-- The native coordinate algebra on each reduced-path chart. -/
noncomputable def chartCoord : (s : Side) → Type u
  | .left => D.leftGroup.Coord
  | .right => D.rightGroup.Coord

local notation "Bᶜ" => chartCoord O π hπ R₀ R M₀ G Chart I h D

noncomputable instance chartCoordCommRing (s : Side) :
    CommRing (Bᶜ s) := by
  cases s <;> simp only [chartCoord] <;> infer_instance

noncomputable instance chartCoordAlgebra (s : Side) :
    Algebra (Sᶜ s) (Bᶜ s) := by
  cases s <;> simp only [chartBase, chartCoord] <;> infer_instance

/-- The quotient map from the global base to each reduced-path chart base. -/
noncomputable def chartBaseMap :
    ∀ s : Side, R →+* Sᶜ s
  | .left => componentQuotient I.ideal D.left
  | .right => componentQuotient I.ideal D.right

local notation "qᶜ" => chartBaseMap O π hπ R₀ R M₀ G Chart I h D

/-- The two constructed evaluations of the reduced-path coordinate equalizer. -/
noncomputable def chartEvaluation : ∀ s : Side,
    ScalarExtensionAlgHom R (Sᶜ s)
      D.coordinateEqualizer
      (Bᶜ s) (qᶜ s)
  | .left => D.evaluateLeftData O π hπ R₀ R M₀ G Chart I h
  | .right => D.evaluateRightData O π hπ R₀ R M₀ G Chart I h

local notation "evᶜ" =>
  chartEvaluation O π hπ R₀ R M₀ G Chart I h D

/-- The actual Hopf comultiplication on each native reduced-path chart
coordinate ring. -/
noncomputable def chartComul : ∀ s : Side,
    Bᶜ s →ₐ[Sᶜ s] Bᶜ s ⊗[Sᶜ s] Bᶜ s
  | .left => D.leftGroup.comulAlgHom
  | .right => D.rightGroup.comulAlgHom

local notation "Δᶜ" => chartComul O π hπ R₀ R M₀ G Chart I h D

/-- The tensor-effectivity statement for the source-ordered reduced quotient
diagram. -/
abbrev TensorEffectivity : Prop :=
  CrossBaseTensorDescent.Effectivity
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ

local notation "Effᶜ" =>
  TensorEffectivity O π hπ R₀ R M₀ G Chart I h D

local notation "TEᶜ" =>
  CrossBaseTensorDescent.tensorEvaluation
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ

theorem chartBaseMap_eq_algebraMap (s : Side) :
    qᶜ s = algebraMap R (Sᶜ s) := by
  cases s <;> rfl

/-- The canonical chart map for the reduced-path global coordinate equalizer
after base change to one component base. -/
noncomputable def nativeCoordinateComparison (s : Side) :
    Sᶜ s ⊗[R] D.coordinateEqualizer →ₐ[Sᶜ s] Bᶜ s :=
  (evᶜ s).baseChange (qᶜ s)
    (chartBaseMap_eq_algebraMap O π hπ R₀ R M₀ G Chart I h D s)

@[simp]
theorem nativeCoordinateComparison_tmul
    (s : Side) (r : Sᶜ s) (a : D.coordinateEqualizer) :
    nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s
        (r ⊗ₜ[R] a) = algebraMap (Sᶜ s) (Bᶜ s) r * evᶜ s a :=
  by
    rw [nativeCoordinateComparison, ScalarExtensionAlgHom.baseChange_tmul]

/-- The canonical comparison from ordinary quotient base change of the
reduced global tensor square to the native tensor square on a chart. -/
noncomputable def nativeTensorComparison (s : Side) :
    Sᶜ s ⊗[R] (D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) →ₐ[Sᶜ s]
      Bᶜ s ⊗[Sᶜ s] Bᶜ s :=
  (Algebra.TensorProduct.map
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
    (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)).comp
  (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
    (Sᶜ s) D.coordinateEqualizer).toAlgHom

@[simp]
theorem nativeTensorComparison_one_tmul
    (s : Side) (z : D.coordinateEqualizer ⊗[R] D.coordinateEqualizer) :
    nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s
      ((1 : Sᶜ s) ⊗ₜ[R] z) =
        CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s z := by
  induction z using TensorProduct.induction_on with
  | zero =>
      rw [TensorProduct.tmul_zero]
      exact (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).map_zero.trans
        ((CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom.map_zero).symm
  | tmul a b =>
      change (Algebra.TensorProduct.map
          (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)
          (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s))
          (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
            (Sᶜ s) D.coordinateEqualizer
            ((1 : Sᶜ s) ⊗ₜ[R] (a ⊗ₜ[R] b))) =
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom (a ⊗ₜ[R] b)
      rw [AffineGroupBaseChange.tensorSquareBaseChangeEquiv_tmul,
        Algebra.TensorProduct.map_tmul]
      rw [nativeCoordinateComparison_tmul, nativeCoordinateComparison_tmul]
      simp [CrossBaseTensorDescent.tensorEvaluation]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      change (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).toRingHom
          ((1 : Sᶜ s) ⊗ₜ[R] x + (1 : Sᶜ s) ⊗ₜ[R] y) =
        (CrossBaseTensorDescent.tensorEvaluation
          Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom (x + y)
      calc
        _ = (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s)
              ((1 : Sᶜ s) ⊗ₜ[R] x) +
            (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s)
              ((1 : Sᶜ s) ⊗ₜ[R] y) :=
          (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s).toRingHom.map_add _ _
        _ = (CrossBaseTensorDescent.tensorEvaluation
              Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom x +
            (CrossBaseTensorDescent.tensorEvaluation
              Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom y :=
          congrArg₂ (.+.) hx hy
        _ = _ :=
          ((CrossBaseTensorDescent.tensorEvaluation
            Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s).toRingHom.map_add x y).symm

theorem nativeTensorComparison_injective_of_coordinate_bijective
    (s : Side)
    (hs : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Injective
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s) := by
  rw [nativeTensorComparison]
  exact (Algebra.TensorProduct.map_bijective hs hs).injective.comp
    (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
      (Sᶜ s) D.coordinateEqualizer).injective

theorem nativeTensorComparison_bijective_of_coordinate_bijective
    (s : Side)
    (hs : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D s)) :
    Function.Bijective
      (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D s) := by
  rw [nativeTensorComparison]
  exact (Algebra.TensorProduct.map_bijective hs hs).comp
    (AffineGroupBaseChange.tensorSquareBaseChangeEquiv
      (Sᶜ s) D.coordinateEqualizer).bijective

/-- Existence of the coordinatewise comultiplication lift for the reduced
two-chart diagram. -/
abbrev ComultiplicationInRange : Prop :=
  CrossBaseTensorDescent.ComultiplicationInRange
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ

/-- Flatness, the source-derived intersection equation, and the two concrete
native-chart comparison maps reduce reduced tensor effectivity to the range
theorem. -/
theorem tensorEffectivity_of_flat_comparisons
    [Module.Flat R D.coordinateEqualizer]
    (hleft : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.left))
    (hright : Function.Bijective
      (nativeCoordinateComparison O π hπ R₀ R M₀ G Chart I h D
        QuotientIndexedTwoChartDiagram.Side.right))
    (hrange : ComultiplicationInRange O π hπ R₀ R M₀ G Chart I h D) :
    Effᶜ :=
  CrossBaseTensorDescent.effectivity_of_inRange_of_twoIdeal_flat
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ
    (I.ideal D.left) (I.ideal D.right)
    (I.selected_inf_eq_bot D.left D.right D.exhaustive)
    QuotientIndexedTwoChartDiagram.Side.left QuotientIndexedTwoChartDiagram.Side.right
    (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.left).toAddMonoidHom
    (nativeTensorComparison O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.right).toAddMonoidHom
    (nativeTensorComparison_injective_of_coordinate_bijective
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.left hleft)
    (nativeTensorComparison_injective_of_coordinate_bijective
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.right hright)
    (fun z => (nativeTensorComparison_one_tmul
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.left z).symm)
    (fun z => (nativeTensorComparison_one_tmul
      O π hπ R₀ R M₀ G Chart I h D
      QuotientIndexedTwoChartDiagram.Side.right z).symm)
    hrange

/-- Native tensor effectivity produces the descended comultiplication on the
source-ordered reduced coordinate equalizer. -/
noncomputable def descendedComulAlgHom (hΔ : Effᶜ) :
    D.coordinateEqualizer →ₐ[R]
      D.coordinateEqualizer ⊗[R] D.coordinateEqualizer :=
  CrossBaseTensorDescent.liftAlgHom
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ hΔ

@[simp]
theorem tensorEvaluation_descendedComulAlgHom
    (hΔ : Effᶜ)
    (a : D.coordinateEqualizer) (s : Side) :
    CrossBaseTensorDescent.tensorEvaluation
        Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ s
        (descendedComulAlgHom O π hπ R₀ R M₀ G Chart I h D hΔ a) =
      Δᶜ s (evᶜ s a) :=
  CrossBaseTensorDescent.evaluation_liftAlgHom
    Sᶜ Bᶜ D.coordinateEqualizer qᶜ evᶜ Δᶜ hΔ a s

end AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram

end VasiuICM
