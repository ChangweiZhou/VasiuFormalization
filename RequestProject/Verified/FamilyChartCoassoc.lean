import RequestProject.Verified.FamilyChartHopfLaws
import RequestProject.Verified.FamilyFlatJointInjectivity

/-!
# Coassociativity of the descended `n`-chart comultiplication

Coassociativity is the one Hopf identity of the descended operations which is
not visible chartwise on the coordinate equalizer itself: both sides live in
the triple tensor product `E ⊗[R] (E ⊗[R] E)`, whose elements are *not*
families.  As in the two-chart case, the identity is therefore proved by
evaluating in the native chart cubes `B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)`
and using that those evaluations are jointly injective.

The joint injectivity comes from flatness: for a finite exhaustive closed
cover `⨅ i, I i = ⊥`, the chart base changes of a flat module are jointly
injective (`FamilyFlatDescent.chartFamilyMap_injective`), and the chart cube
evaluation factors through the chart base change of the cube along a
comparison map which is bijective whenever the chart coordinate comparison
`(R ⧸ I i) ⊗[R] E → B i` is.

Main results:

* `rightTripleEvaluation` — evaluation of the right-associated global cube in
  the native chart cube, and its comparison `nativeRightTripleComparisonAdd`;
* `nativeRightTripleComparisonAdd_bijective` — functoriality of bijectivity;
* `rightTripleEvaluations_jointlyInjective_of_family_flat`;
* `hopfComul_coassoc` — coassociativity of the descended comultiplication.
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

open FamilyIdealQuotientEqualizer

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

section Coassoc

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
variable [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

local notation "𝔈" => Equalizer B Q rl rr

local notation "TE" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr)

/-! ## The native chart cube and its evaluation -/

/-- Base change distributes over a tensor product, computed on pure
tensors. -/
theorem distribBaseChange_tmul_tmul {A M N : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (t : A) (m : M) (n : N) :
    TensorProduct.AlgebraTensorModule.distribBaseChange R A M N (t ⊗ₜ[R] (m ⊗ₜ[R] n)) =
      (t ⊗ₜ[R] m) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] n) := by
  rw [← LinearEquiv.eq_symm_apply]
  simp [TensorProduct.AlgebraTensorModule.distribBaseChange,
    TensorProduct.AlgebraTensorModule.cancelBaseChange]

/-- Evaluation of the right-associated global tensor cube in the native
right-associated tensor cube of a chart. -/
noncomputable def rightTripleEvaluation (i : ι) :
    ScalarExtensionAlgHom R (R ⧸ I i)
      (𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈))
      (B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)) (Ideal.Quotient.mk (I i)) := by
  let incL : B i →ₐ[R] B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i) :=
    (Algebra.TensorProduct.includeLeft :
      B i →ₐ[R ⧸ I i] B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)).restrictScalars R
  let incR : (B i ⊗[R ⧸ I i] B i) →ₐ[R] B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i) :=
    (Algebra.TensorProduct.includeRight :
      (B i ⊗[R ⧸ I i] B i) →ₐ[R ⧸ I i]
        B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)).restrictScalars R
  let teR : ((Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr)) →ₐ[R]
      (B i ⊗[R ⧸ I i] B i) :=
    { toRingHom :=
        (CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B
          (Equalizer B Q rl rr) (fun i => Ideal.Quotient.mk (I i))
          (chartScalarEvaluation I B Q rl rr) i).toRingHom
      commutes' := fun r => by
        show CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B
            (Equalizer B Q rl rr) (fun i => Ideal.Quotient.mk (I i))
            (chartScalarEvaluation I B Q rl rr) i (algebraMap R _ r) = _
        rw [ScalarExtensionAlgHom.commutes,
          IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i ⊗[R ⧸ I i] B i) r]
        rfl }
  let lift := Algebra.TensorProduct.lift (incL.comp (evaluate B Q rl rr i))
    (incR.comp teR) (fun x y => by
      show (incL.comp (evaluate B Q rl rr i)) x * (incR.comp teR) y =
        (incR.comp teR) y * (incL.comp (evaluate B Q rl rr i)) x
      exact mul_comm (G := B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)) _ _)
  exact
    { toRingHom := lift.toRingHom
      commutes' := fun r => by
        show lift (algebraMap R _ r) = _
        rw [lift.commutes r,
          IsScalarTower.algebraMap_apply R (R ⧸ I i)
            (B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i)) r]
        rfl }

@[simp]
theorem rightTripleEvaluation_tmul (i : ι) (a : 𝔈) (z : 𝔈 ⊗[R] 𝔈) :
    rightTripleEvaluation I B Q rl rr i (a ⊗ₜ[R] z) =
      a.1 i ⊗ₜ[R ⧸ I i] TE i z := by
  simp [rightTripleEvaluation]

/-! ## The chart comparison maps -/

/-- The canonical comparison from the chart base change of the coordinate
equalizer to the chart algebra. -/
noncomputable def chartComparison (i : ι) :
    (R ⧸ I i) ⊗[R] 𝔈 →ₐ[R ⧸ I i] B i :=
  (chartScalarEvaluation I B Q rl rr i).baseChange (Ideal.Quotient.mk (I i)) rfl

@[simp]
theorem chartComparison_tmul (i : ι) (t : R ⧸ I i) (a : 𝔈) :
    chartComparison I B Q rl rr i (t ⊗ₜ[R] a) =
      algebraMap (R ⧸ I i) (B i) t * a.1 i :=
  ScalarExtensionAlgHom.baseChange_tmul (Ideal.Quotient.mk (I i))
    (chartScalarEvaluation I B Q rl rr i) rfl t a

/-- **Milnor patching makes the chart comparison bijective.**  If a chart
evaluation is surjective with kernel exactly `I i • E`, then the canonical
comparison from the chart base change of `E` to the chart algebra is an
isomorphism. -/
theorem chartComparison_bijective (i : ι)
    (hsurj : Function.Surjective (evaluate B Q rl rr i))
    (hker : LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I i • (⊤ : Submodule R (Equalizer B Q rl rr))) :
    Function.Bijective (chartComparison I B Q rl rr i) := by
  have hEq : ∀ z : (R ⧸ I i) ⊗[R] 𝔈,
      chartComparison I B Q rl rr i z = chartBaseChangeEquiv (I i) i hsurj hker z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul t x =>
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
        have hsmul : (Ideal.Quotient.mk (I i) r) ⊗ₜ[R] x = r • ((1 : R ⧸ I i) ⊗ₜ[R] x) := by
          rw [TensorProduct.smul_tmul']
          congr 1
          simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
        rw [chartComparison_tmul, hsmul, map_smul, chartBaseChangeEquiv_one_tmul,
          ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply R (R ⧸ I i) (B i),
          ← Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hfun : ⇑(chartComparison I B Q rl rr i) =
      ⇑(chartBaseChangeEquiv (I i) i hsurj hker) := funext hEq
  rw [hfun]
  exact (chartBaseChangeEquiv (I i) i hsurj hker).bijective

/-! ### The tensor-square comparison and effectivity from Milnor patching -/

/-- The canonical additive comparison from ordinary chart base change of the
global tensor square to the native chart tensor square. -/
noncomputable def nativeTensorComparisonAdd (i : ι) :
    ((R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈)) →+ B i ⊗[R ⧸ I i] B i := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr) (Equalizer B Q rl rr)
  let f := (chartComparison I B Q rl rr i).toLinearMap
  exact ((TensorProduct.map f f).comp distribute.toLinearMap).toAddMonoidHom

@[simp]
theorem nativeTensorComparisonAdd_tmul (i : ι) (t : R ⧸ I i) (z : 𝔈 ⊗[R] 𝔈) :
    nativeTensorComparisonAdd I B Q rl rr i (t ⊗ₜ[R] z) = t • TE i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp [(TE i).toRingHom.map_zero]
  | tmul a b =>
      simp only [nativeTensorComparisonAdd, CrossBaseTensorDescent.tensorEvaluation_tmul,
        chartScalarEvaluation_apply, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp,
        Function.comp_apply, LinearEquiv.coe_coe, distribBaseChange_tmul_tmul,
        TensorProduct.map_tmul, AlgHom.toLinearMap_apply, chartComparison_tmul,
        map_one, one_mul]
      rw [← Algebra.smul_def]
      exact (TensorProduct.smul_tmul' t (a.1 i) (b.1 i)).symm
  | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, smul_add, hx, hy]

@[simp]
theorem nativeTensorComparisonAdd_one_tmul (i : ι) (z : 𝔈 ⊗[R] 𝔈) :
    nativeTensorComparisonAdd I B Q rl rr i ((1 : R ⧸ I i) ⊗ₜ[R] z) = TE i z := by
  rw [nativeTensorComparisonAdd_tmul, one_smul]

/-- Bijectivity of a chart's coordinate comparison propagates to the tensor
square. -/
theorem nativeTensorComparisonAdd_bijective (i : ι)
    (hi : Function.Bijective (chartComparison I B Q rl rr i)) :
    Function.Bijective (nativeTensorComparisonAdd I B Q rl rr i) := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr) (Equalizer B Q rl rr)
  let f := (chartComparison I B Q rl rr i).toLinearMap
  change Function.Bijective ((TensorProduct.map f f).comp distribute.toLinearMap)
  exact (TensorProduct.map_bijective hi hi).comp distribute.bijective

/-- **Tensor effectivity from Milnor patching.**  For a flat coordinate
equalizer over a finite exhaustive closed cover whose chart comparisons are
bijective, only the range condition remains: uniqueness is automatic. -/
theorem comulEffectivity_of_inRange_of_milnor [Fintype ι]
    (hbot : (⨅ i, I i) = ⊥)
    [Module.Flat R (Equalizer B Q rl rr)]
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (hrange : ComulInRange I B Q rl rr (chartComul I B)) :
    ComulEffectivity I B Q rl rr (chartComul I B) :=
  comulEffectivity_of_inRange_of_flat I B Q rl rr (chartComul I B) hbot
    (nativeTensorComparisonAdd I B Q rl rr)
    (fun i => (nativeTensorComparisonAdd_bijective I B Q rl rr i (hbij i)).injective)
    (fun i z => (nativeTensorComparisonAdd_one_tmul I B Q rl rr i z).symm) hrange

/-- The canonical additive comparison from ordinary chart base change of the
right-associated cube to the native chart cube. -/
noncomputable def nativeRightTripleComparisonAdd (i : ι) :
    ((R ⧸ I i) ⊗[R] (𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈))) →+
      B i ⊗[R ⧸ I i] (B i ⊗[R ⧸ I i] B i) := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr)
      ((Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr))
  let distributeInner := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr) (Equalizer B Q rl rr)
  let f := (chartComparison I B Q rl rr i).toLinearMap
  let mapInner := TensorProduct.map f f
  let mapCube := TensorProduct.map f mapInner
  exact (mapCube.comp
    ((TensorProduct.congr
      (LinearEquiv.refl (R ⧸ I i) ((R ⧸ I i) ⊗[R] (Equalizer B Q rl rr)))
      distributeInner).toLinearMap.comp distribute.toLinearMap)).toAddMonoidHom

set_option maxHeartbeats 3000000 in
@[simp]
theorem nativeRightTripleComparisonAdd_tmul (i : ι) (t : R ⧸ I i)
    (z : 𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈)) :
    nativeRightTripleComparisonAdd I B Q rl rr i (t ⊗ₜ[R] z) =
      t • rightTripleEvaluation I B Q rl rr i z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
          simp only [nativeRightTripleComparisonAdd, rightTripleEvaluation_tmul,
            CrossBaseTensorDescent.tensorEvaluation_tmul,
            chartScalarEvaluation_apply,
            LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
            LinearEquiv.coe_coe, distribBaseChange_tmul_tmul,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            TensorProduct.congr_tmul, LinearEquiv.refl_apply,
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            chartComparison_tmul, map_one, one_mul]
          rw [← Algebra.smul_def]
          exact (TensorProduct.smul_tmul' t (a.1 i) (b.1 i ⊗ₜ[R ⧸ I i] c.1 i)).symm
      | add x y hx hy =>
          rw [TensorProduct.tmul_add, TensorProduct.tmul_add,
            map_add, map_add, smul_add, hx, hy]
  | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, smul_add, hx, hy]

@[simp]
theorem nativeRightTripleComparisonAdd_one_tmul (i : ι)
    (z : 𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈)) :
    nativeRightTripleComparisonAdd I B Q rl rr i ((1 : R ⧸ I i) ⊗ₜ[R] z) =
      rightTripleEvaluation I B Q rl rr i z := by
  rw [nativeRightTripleComparisonAdd_tmul, one_smul]

/-- Bijectivity of a chart's coordinate comparison propagates functorially
through the right-associated tensor cube. -/
theorem nativeRightTripleComparisonAdd_bijective (i : ι)
    (hi : Function.Bijective (chartComparison I B Q rl rr i)) :
    Function.Bijective (nativeRightTripleComparisonAdd I B Q rl rr i) := by
  let distribute := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr)
      ((Equalizer B Q rl rr) ⊗[R] (Equalizer B Q rl rr))
  let distributeInner := TensorProduct.AlgebraTensorModule.distribBaseChange
    R (R ⧸ I i) (Equalizer B Q rl rr) (Equalizer B Q rl rr)
  let f := (chartComparison I B Q rl rr i).toLinearMap
  let mapInner := TensorProduct.map f f
  let mapCube := TensorProduct.map f mapInner
  change Function.Bijective
    (mapCube.comp
      ((TensorProduct.congr
        (LinearEquiv.refl (R ⧸ I i) ((R ⧸ I i) ⊗[R] (Equalizer B Q rl rr)))
        distributeInner).toLinearMap.comp distribute.toLinearMap))
  exact (TensorProduct.map_bijective hi (TensorProduct.map_bijective hi hi)).comp
    ((distribute.trans
      (TensorProduct.congr
        (LinearEquiv.refl (R ⧸ I i) ((R ⧸ I i) ⊗[R] (Equalizer B Q rl rr)))
        distributeInner)).bijective)

/-! ## Joint injectivity of the cube evaluations -/

/-- **Joint injectivity of the native cube evaluations.**  For a finite
exhaustive closed cover and a flat cube, two elements of the global cube
agreeing in every native chart cube are equal. -/
theorem rightTripleEvaluations_jointlyInjective_of_family_flat [Fintype ι]
    (hbot : (⨅ i, I i) = ⊥)
    [Module.Flat R (𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈))]
    (hinj : ∀ i, Function.Injective (nativeRightTripleComparisonAdd I B Q rl rr i))
    {z w : 𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈)}
    (hzw : ∀ i : ι,
      rightTripleEvaluation I B Q rl rr i z =
        rightTripleEvaluation I B Q rl rr i w) : z = w := by
  refine FamilyFlatDescent.eq_of_forall_one_tmul_eq I hbot fun i => ?_
  apply hinj i
  rw [nativeRightTripleComparisonAdd_one_tmul, nativeRightTripleComparisonAdd_one_tmul]
  exact hzw i

/-! ## Coassociativity -/

variable (hΔ : ComulEffectivity I B Q rl rr (chartComul I B))

/-- Cube evaluation of the descended comultiplication in the second tensor
factor. -/
theorem rightTripleEvaluation_lTensor_hopfComul (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    rightTripleEvaluation I B Q rl rr i
        ((hopfComul I B Q rl rr hΔ).toLinearMap.lTensor (Equalizer B Q rl rr) z) =
      (chartComul I B i).toLinearMap.lTensor (B i) (TE i z) := by
  induction z using TensorProduct.induction_on with
  | zero => exact (rightTripleEvaluation I B Q rl rr i).toRingHom.map_zero
  | tmul a b =>
      rw [LinearMap.lTensor_tmul, rightTripleEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.lTensor_tmul]
      exact congrArg (fun y => a.1 i ⊗ₜ[R ⧸ I i] y)
        (tensorEvaluation_hopfComul I B Q rl rr hΔ b i)
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Compatibility of right-associated cube evaluation with reassociating a
pure tensor whose left factor already lies in the tensor square. -/
theorem rightTripleEvaluation_assoc_tmul (x : 𝔈 ⊗[R] 𝔈) (b : 𝔈) (i : ι) :
    rightTripleEvaluation I B Q rl rr i
        (TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
          (Equalizer B Q rl rr) (x ⊗ₜ[R] b)) =
      TensorProduct.assoc (R ⧸ I i) (B i) (B i) (B i)
        (TE i x ⊗ₜ[R ⧸ I i] b.1 i) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
      rw [show TE i (0 : 𝔈 ⊗[R] 𝔈) = 0 from (TE i).toRingHom.map_zero,
        TensorProduct.zero_tmul, map_zero]
  | tmul a c =>
      rw [TensorProduct.assoc_tmul, rightTripleEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, TensorProduct.assoc_tmul]
      rfl
  | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add,
        show TE i (x + y) = TE i x + TE i y from (TE i).toRingHom.map_add x y,
        TensorProduct.add_tmul, map_add, hx, hy]

/-- Cube evaluation of the descended comultiplication in the first tensor
factor, followed by the canonical associator. -/
theorem rightTripleEvaluation_assoc_rTensor_hopfComul (z : 𝔈 ⊗[R] 𝔈) (i : ι) :
    rightTripleEvaluation I B Q rl rr i
        (TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
          (Equalizer B Q rl rr)
          ((hopfComul I B Q rl rr hΔ).toLinearMap.rTensor (Equalizer B Q rl rr) z)) =
      TensorProduct.assoc (R ⧸ I i) (B i) (B i) (B i)
        ((chartComul I B i).toLinearMap.rTensor (B i) (TE i z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
      have h0 : rightTripleEvaluation I B Q rl rr i 0 = 0 :=
        (rightTripleEvaluation I B Q rl rr i).toRingHom.map_zero
      have h1 : TE i (0 : 𝔈 ⊗[R] 𝔈) = 0 := (TE i).toRingHom.map_zero
      simp only [map_zero, h0, h1]
  | tmul a b =>
      rw [LinearMap.rTensor_tmul, rightTripleEvaluation_assoc_tmul,
        CrossBaseTensorDescent.tensorEvaluation_tmul, LinearMap.rTensor_tmul]
      exact congrArg (TensorProduct.assoc (R ⧸ I i) (B i) (B i) (B i))
        (congrArg (fun y => y ⊗ₜ[R ⧸ I i] b.1 i)
          (tensorEvaluation_hopfComul I B Q rl rr hΔ a i))
  | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, map_add, map_add, hx, hy]

/-- **Coassociativity of the descended `n`-chart comultiplication.** -/
theorem hopfComul_coassoc [Fintype ι]
    (hbot : (⨅ i, I i) = ⊥)
    [Module.Flat R (𝔈 ⊗[R] (𝔈 ⊗[R] 𝔈))]
    (hinj : ∀ i, Function.Injective (nativeRightTripleComparisonAdd I B Q rl rr i))
    (a : 𝔈) :
    TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
        (Equalizer B Q rl rr)
        ((hopfComul I B Q rl rr hΔ).toLinearMap.rTensor (Equalizer B Q rl rr)
          (hopfComul I B Q rl rr hΔ a)) =
      (hopfComul I B Q rl rr hΔ).toLinearMap.lTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a) := by
  refine rightTripleEvaluations_jointlyInjective_of_family_flat I B Q rl rr hbot hinj
    fun i => ?_
  rw [rightTripleEvaluation_assoc_rTensor_hopfComul, rightTripleEvaluation_lTensor_hopfComul,
    tensorEvaluation_hopfComul]
  exact Coalgebra.coassoc_apply (R := R ⧸ I i) (A := B i) (a.1 i)

/-- Coassociativity with cube flatness deduced from flatness of the
coordinate equalizer itself. -/
theorem hopfComul_coassoc_of_coordinate_flat [Fintype ι]
    (hbot : (⨅ i, I i) = ⊥)
    [Module.Flat R (Equalizer B Q rl rr)]
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (a : 𝔈) :
    TensorProduct.assoc R (Equalizer B Q rl rr) (Equalizer B Q rl rr)
        (Equalizer B Q rl rr)
        ((hopfComul I B Q rl rr hΔ).toLinearMap.rTensor (Equalizer B Q rl rr)
          (hopfComul I B Q rl rr hΔ a)) =
      (hopfComul I B Q rl rr hΔ).toLinearMap.lTensor (Equalizer B Q rl rr)
        (hopfComul I B Q rl rr hΔ a) :=
  hopfComul_coassoc I B Q rl rr hΔ hbot
    (fun i => (nativeRightTripleComparisonAdd_bijective I B Q rl rr i (hbij i)).injective) a

end Coassoc

end FamilyChartEqualizer

end VasiuICM
