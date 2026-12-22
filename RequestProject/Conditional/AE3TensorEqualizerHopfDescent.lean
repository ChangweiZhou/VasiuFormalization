import RequestProject.Conditional.AE3RepresentedEqualizerEffectivity
import RequestProject.Concrete.TwoIdealQuotientEqualizer

/-!
# Tensor-equalizer input for represented Hopf descent

The compatible-family equalizer already has canonical evaluations into every
local coordinate Hopf algebra.  This file isolates the exact tensor statement
needed to recover its comultiplication: every coordinatewise local
comultiplication has a unique lift through the tensor squares of those
evaluations.

This is deliberately stated on the actual equalizer and its actual local
groups.  It is not a supplied Hopf structure, nor a family of compatibility
equalities for an arbitrary such structure.  Uniqueness constructs an algebra
homomorphism `E →ₐ E ⊗ E` and proves its evaluation formula.  The counit
and antipode evaluation formulas are proved alongside it.
-/

namespace VasiuICM

universe uR uI uA

open scoped TensorProduct

/-! ## Base-independent unique tensor lift -/

namespace TensorTargetDescent

universe uE uJ uB uT

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (B : J → Type uB) [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)]
variable (T : J → Type uT) [∀ j, CommRing (T j)] [∀ j, Algebra R (T j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (ev : ∀ j, E →ₐ[R] B j)
variable (tensorEval : ∀ j, E ⊗[R] E →ₐ[R] T j)
variable (localComul : ∀ j, B j →ₐ[R] T j)

/-- Unique effectivity with an arbitrary target family.  In the
quotient-indexed application `T j` can be the native chart tensor product
`B j ⊗[R/I_j] B j`, rather than the incorrectly common-base tensor product. -/
def Effectivity : Prop :=
  ∀ a : E, ∃! z : E ⊗[R] E, ∀ j : J,
    tensorEval j z = localComul j (ev j a)

def ComultiplicationInRange : Prop :=
  ∀ a : E, ∃ z : E ⊗[R] E, ∀ j : J,
    tensorEval j z = localComul j (ev j a)

def TensorEvaluationsJointlyInjective : Prop :=
  ∀ z w : E ⊗[R] E, (∀ j : J, tensorEval j z = tensorEval j w) → z = w

/-- For an exhaustive two-component base, flatness of the global tensor
square reduces joint injectivity to injective comparisons from its two
ordinary quotient base changes into the native chart tensor targets.

Thus the uniqueness half of tensor descent is not an independent supplier:
it follows from the concrete intersection equation and the two actual local
comparison maps. -/
theorem tensorEvaluationsJointlyInjective_of_twoIdeal_flat
    (I K : Ideal R) (hIK : I ⊓ K = ⊥) (left right : J)
    [Module.Flat R E]
    (leftComparison :
      (R ⧸ I) ⊗[R] (E ⊗[R] E) →ₗ[R] T left)
    (rightComparison :
      (R ⧸ K) ⊗[R] (E ⊗[R] E) →ₗ[R] T right)
    (hleftInjective : Function.Injective leftComparison)
    (hrightInjective : Function.Injective rightComparison)
    (hleft : ∀ z : E ⊗[R] E,
      tensorEval left z =
        leftComparison ((Ideal.Quotient.mk I 1) ⊗ₜ[R] z))
    (hright : ∀ z : E ⊗[R] E,
      tensorEval right z =
        rightComparison ((Ideal.Quotient.mk K 1) ⊗ₜ[R] z)) :
    TensorEvaluationsJointlyInjective T E tensorEval := by
  intro z w hzw
  apply TwoIdealQuotientEqualizer.flatComponentPair_injective
    I K (E ⊗[R] E) hIK
  rw [TwoIdealQuotientEqualizer.flatComponentPair_apply,
    TwoIdealQuotientEqualizer.flatComponentPair_apply]
  apply Prod.ext
  · apply hleftInjective
    exact (hleft z).symm.trans ((hzw left).trans (hleft w))
  · apply hrightInjective
    exact (hright z).symm.trans ((hzw right).trans (hright w))

theorem effectivity_of_inRange_of_jointlyInjective
    (hrange : ComultiplicationInRange B T E ev tensorEval localComul)
    (hinj : TensorEvaluationsJointlyInjective T E tensorEval) :
    Effectivity B T E ev tensorEval localComul := by
  intro a
  obtain ⟨z, hz⟩ := hrange a
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hinj w z (fun j ↦ (hw j).trans (hz j).symm)

/-- On two components, the unique tensor lift follows from existence plus
flatness and the two injective native-chart comparison maps.  In particular,
callers no longer supply a separate joint-injectivity proposition. -/
theorem effectivity_of_inRange_of_twoIdeal_flat
    (I K : Ideal R) (hIK : I ⊓ K = ⊥) (left right : J)
    [Module.Flat R E]
    (leftComparison :
      (R ⧸ I) ⊗[R] (E ⊗[R] E) →ₗ[R] T left)
    (rightComparison :
      (R ⧸ K) ⊗[R] (E ⊗[R] E) →ₗ[R] T right)
    (hleftInjective : Function.Injective leftComparison)
    (hrightInjective : Function.Injective rightComparison)
    (hleft : ∀ z : E ⊗[R] E,
      tensorEval left z =
        leftComparison ((Ideal.Quotient.mk I 1) ⊗ₜ[R] z))
    (hright : ∀ z : E ⊗[R] E,
      tensorEval right z =
        rightComparison ((Ideal.Quotient.mk K 1) ⊗ₜ[R] z))
    (hrange : ComultiplicationInRange B T E ev tensorEval localComul) :
    Effectivity B T E ev tensorEval localComul :=
  effectivity_of_inRange_of_jointlyInjective B T E ev tensorEval localComul
    hrange
    (tensorEvaluationsJointlyInjective_of_twoIdeal_flat T E tensorEval
      I K hIK left right leftComparison rightComparison hleftInjective
        hrightInjective hleft hright)

variable (h : Effectivity B T E ev tensorEval localComul)

noncomputable def liftFun (a : E) : E ⊗[R] E :=
  Classical.choose (h a)

theorem evaluation_liftFun (a : E) (j : J) :
    tensorEval j (liftFun B T E ev tensorEval localComul h a) =
      localComul j (ev j a) :=
  (Classical.choose_spec (h a)).1 j

theorem liftFun_unique (a : E) (z : E ⊗[R] E)
    (hz : ∀ j : J, tensorEval j z = localComul j (ev j a)) :
    z = liftFun B T E ev tensorEval localComul h a :=
  (Classical.choose_spec (h a)).2 z hz

/-- The target-family unique lift is automatically an algebra homomorphism;
the quotient-base specialization therefore needs no fake common-base Hopf
structure. -/
noncomputable def liftAlgHom : E →ₐ[R] E ⊗[R] E where
  toFun := liftFun B T E ev tensorEval localComul h
  map_one' := by
    symm
    apply liftFun_unique B T E ev tensorEval localComul h (1 : E)
    intro j
    simp
  map_mul' a b := by
    symm
    apply liftFun_unique B T E ev tensorEval localComul h (a * b)
    intro j
    rw [map_mul, evaluation_liftFun B T E ev tensorEval localComul h,
      evaluation_liftFun B T E ev tensorEval localComul h]
    simp
  map_zero' := by
    symm
    apply liftFun_unique B T E ev tensorEval localComul h (0 : E)
    intro j
    simp
  map_add' a b := by
    symm
    apply liftFun_unique B T E ev tensorEval localComul h (a + b)
    intro j
    rw [map_add, evaluation_liftFun B T E ev tensorEval localComul h,
      evaluation_liftFun B T E ev tensorEval localComul h]
    simp
  commutes' r := by
    symm
    apply liftFun_unique B T E ev tensorEval localComul h (algebraMap R E r)
    intro j
    simpa [Algebra.TensorProduct.algebraMap_apply] using! (tensorEval j).commutes r

@[simp]
theorem evaluation_liftAlgHom (a : E) (j : J) :
    tensorEval j (liftAlgHom B T E ev tensorEval localComul h a) =
      localComul j (ev j a) :=
  evaluation_liftFun B T E ev tensorEval localComul h a j

theorem tensorEvaluation_comp_liftAlgHom (j : J) :
    (tensorEval j).comp (liftAlgHom B T E ev tensorEval localComul h) =
      (localComul j).comp (ev j) := by
  ext a
  exact evaluation_liftAlgHom B T E ev tensorEval localComul h a j

end TensorTargetDescent

/-! ## Cross-base tensor descent -/

namespace CrossBaseTensorDescent

universe uE uJ uS uB

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (S : J → Type uS) [∀ j, CommRing (S j)]
variable (B : J → Type uB) [∀ j, CommRing (B j)]
variable [∀ j, Algebra (S j) (B j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (baseMap : ∀ j, R →+* S j)
variable (ev : ∀ j,
  ScalarExtensionAlgHom R (S j) E (B j) (baseMap j))
variable (localComul : ∀ j, B j →ₐ[S j] B j ⊗[S j] B j)

/-- Evaluation of the global tensor square in the native tensor square of a
chart whose base is reached by a nontrivial quotient map. -/
noncomputable def tensorEvaluation (j : J) :
    ScalarExtensionAlgHom R (S j) (E ⊗[R] E)
      (B j ⊗[S j] B j) (baseMap j) := by
  let targetMap : R →+* B j ⊗[S j] B j :=
    (algebraMap (S j) (B j ⊗[S j] B j)).comp (baseMap j)
  letI : Algebra R (B j ⊗[S j] B j) := targetMap.toAlgebra
  let left : E →ₐ[R] B j ⊗[S j] B j :=
    { toRingHom :=
        (Algebra.TensorProduct.includeLeft :
          B j →ₐ[S j] B j ⊗[S j] B j).toRingHom.comp (ev j).toRingHom
      commutes' := fun r => by
        change (Algebra.TensorProduct.includeLeft :
          B j →ₐ[S j] B j ⊗[S j] B j)
            ((ev j).toRingHom (algebraMap R E r)) =
          algebraMap (S j) (B j ⊗[S j] B j) (baseMap j r)
        rw [(ev j).commutes']
        exact (Algebra.TensorProduct.includeLeft :
          B j →ₐ[S j] B j ⊗[S j] B j).commutes (baseMap j r) }
  let right : E →ₐ[R] B j ⊗[S j] B j :=
    { toRingHom :=
        (Algebra.TensorProduct.includeRight :
          B j →ₐ[S j] B j ⊗[S j] B j).toRingHom.comp (ev j).toRingHom
      commutes' := fun r => by
        change (Algebra.TensorProduct.includeRight :
          B j →ₐ[S j] B j ⊗[S j] B j)
            ((ev j).toRingHom (algebraMap R E r)) =
          algebraMap (S j) (B j ⊗[S j] B j) (baseMap j r)
        rw [(ev j).commutes']
        exact (Algebra.TensorProduct.includeRight :
          B j →ₐ[S j] B j ⊗[S j] B j).commutes (baseMap j r) }
  let lift := Algebra.TensorProduct.lift left right (fun _ _ => Commute.all _ _)
  exact
    { toRingHom := lift.toRingHom
      commutes' := fun r => lift.commutes r }

@[simp]
theorem tensorEvaluation_tmul (j : J) (a b : E) :
    tensorEvaluation S B E baseMap ev j (a ⊗ₜ[R] b) =
      ev j a ⊗ₜ[S j] ev j b := by
  simp [tensorEvaluation]

/-- Unique native-chart tensor effectivity over varying quotient bases. -/
def Effectivity : Prop :=
  ∀ a : E, ∃! z : E ⊗[R] E, ∀ j : J,
    tensorEvaluation S B E baseMap ev j z = localComul j (ev j a)

def ComultiplicationInRange : Prop :=
  ∀ a : E, ∃ z : E ⊗[R] E, ∀ j : J,
    tensorEvaluation S B E baseMap ev j z = localComul j (ev j a)

def TensorEvaluationsJointlyInjective : Prop :=
  ∀ z w : E ⊗[R] E,
    (∀ j : J, tensorEvaluation S B E baseMap ev j z =
      tensorEvaluation S B E baseMap ev j w) → z = w

/-- For two quotient charts, flatness of the global coordinate algebra and
injective comparisons from ordinary quotient base change derive the
joint-injectivity half of native tensor descent. -/
theorem tensorEvaluationsJointlyInjective_of_twoIdeal_flat
    (I K : Ideal R) (hIK : I ⊓ K = ⊥) (left right : J)
    [Module.Flat R E]
    (leftComparison :
      (R ⧸ I) ⊗[R] (E ⊗[R] E) →+
        B left ⊗[S left] B left)
    (rightComparison :
      (R ⧸ K) ⊗[R] (E ⊗[R] E) →+
        B right ⊗[S right] B right)
    (hleftInjective : Function.Injective leftComparison)
    (hrightInjective : Function.Injective rightComparison)
    (hleft : ∀ z : E ⊗[R] E,
      tensorEvaluation S B E baseMap ev left z =
        leftComparison ((Ideal.Quotient.mk I 1) ⊗ₜ[R] z))
    (hright : ∀ z : E ⊗[R] E,
      tensorEvaluation S B E baseMap ev right z =
        rightComparison ((Ideal.Quotient.mk K 1) ⊗ₜ[R] z)) :
    TensorEvaluationsJointlyInjective S B E baseMap ev := by
  intro z w hzw
  apply TwoIdealQuotientEqualizer.flatComponentPair_injective
    I K (E ⊗[R] E) hIK
  rw [TwoIdealQuotientEqualizer.flatComponentPair_apply,
    TwoIdealQuotientEqualizer.flatComponentPair_apply]
  apply Prod.ext
  · apply hleftInjective
    exact (hleft z).symm.trans ((hzw left).trans (hleft w))
  · apply hrightInjective
    exact (hright z).symm.trans ((hzw right).trans (hright w))

theorem effectivity_of_inRange_of_jointlyInjective
    (hrange : ComultiplicationInRange S B E baseMap ev localComul)
    (hinj : TensorEvaluationsJointlyInjective S B E baseMap ev) :
    Effectivity S B E baseMap ev localComul := by
  intro a
  obtain ⟨z, hz⟩ := hrange a
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hinj w z (fun j ↦ (hw j).trans (hz j).symm)

/-- The direct two-chart constructor: range plus flat base-change comparisons
produce native tensor effectivity, with no separate uniqueness supplier. -/
theorem effectivity_of_inRange_of_twoIdeal_flat
    (I K : Ideal R) (hIK : I ⊓ K = ⊥) (left right : J)
    [Module.Flat R E]
    (leftComparison :
      (R ⧸ I) ⊗[R] (E ⊗[R] E) →+
        B left ⊗[S left] B left)
    (rightComparison :
      (R ⧸ K) ⊗[R] (E ⊗[R] E) →+
        B right ⊗[S right] B right)
    (hleftInjective : Function.Injective leftComparison)
    (hrightInjective : Function.Injective rightComparison)
    (hleft : ∀ z : E ⊗[R] E,
      tensorEvaluation S B E baseMap ev left z =
        leftComparison ((Ideal.Quotient.mk I 1) ⊗ₜ[R] z))
    (hright : ∀ z : E ⊗[R] E,
      tensorEvaluation S B E baseMap ev right z =
        rightComparison ((Ideal.Quotient.mk K 1) ⊗ₜ[R] z))
    (hrange : ComultiplicationInRange S B E baseMap ev localComul) :
    Effectivity S B E baseMap ev localComul :=
  effectivity_of_inRange_of_jointlyInjective S B E baseMap ev localComul
    hrange
    (tensorEvaluationsJointlyInjective_of_twoIdeal_flat
      S B E baseMap ev I K hIK left right leftComparison rightComparison
        hleftInjective hrightInjective hleft hright)

variable (h : Effectivity S B E baseMap ev localComul)

noncomputable def liftFun (a : E) : E ⊗[R] E :=
  Classical.choose (h a)

theorem evaluation_liftFun (a : E) (j : J) :
    tensorEvaluation S B E baseMap ev j
        (liftFun S B E baseMap ev localComul h a) =
      localComul j (ev j a) :=
  (Classical.choose_spec (h a)).1 j

theorem liftFun_unique (a : E) (z : E ⊗[R] E)
    (hz : ∀ j : J,
      tensorEvaluation S B E baseMap ev j z = localComul j (ev j a)) :
    z = liftFun S B E baseMap ev localComul h a :=
  (Classical.choose_spec (h a)).2 z hz

/-- The unique native-chart lift is an `R`-algebra homomorphism; its algebra
laws are consequences of uniqueness. -/
noncomputable def liftAlgHom : E →ₐ[R] E ⊗[R] E where
  toFun := liftFun S B E baseMap ev localComul h
  map_one' := by
    symm
    apply liftFun_unique S B E baseMap ev localComul h 1
    intro j
    calc
      tensorEvaluation S B E baseMap ev j 1 = 1 :=
        (tensorEvaluation S B E baseMap ev j).toRingHom.map_one
      _ = localComul j (ev j 1) := by
        rw [(ev j).toRingHom.map_one]
        exact (localComul j).map_one.symm
  map_mul' a b := by
    symm
    apply liftFun_unique S B E baseMap ev localComul h (a * b)
    intro j
    rw [(tensorEvaluation S B E baseMap ev j).toRingHom.map_mul,
      evaluation_liftFun S B E baseMap ev localComul h,
      evaluation_liftFun S B E baseMap ev localComul h,
      (ev j).toRingHom.map_mul]
    exact (localComul j).map_mul _ _ |>.symm
  map_zero' := by
    symm
    apply liftFun_unique S B E baseMap ev localComul h 0
    intro j
    calc
      tensorEvaluation S B E baseMap ev j 0 = 0 :=
        (tensorEvaluation S B E baseMap ev j).toRingHom.map_zero
      _ = localComul j (ev j 0) := by
        rw [(ev j).toRingHom.map_zero]
        exact (localComul j).map_zero.symm
  map_add' a b := by
    symm
    apply liftFun_unique S B E baseMap ev localComul h (a + b)
    intro j
    rw [(tensorEvaluation S B E baseMap ev j).toRingHom.map_add,
      evaluation_liftFun S B E baseMap ev localComul h,
      evaluation_liftFun S B E baseMap ev localComul h,
      (ev j).toRingHom.map_add]
    exact (localComul j).map_add _ _ |>.symm
  commutes' r := by
    symm
    apply liftFun_unique S B E baseMap ev localComul h (algebraMap R E r)
    intro j
    rw [ScalarExtensionAlgHom.commutes, ScalarExtensionAlgHom.commutes,
      (localComul j).commutes]

@[simp]
theorem evaluation_liftAlgHom (a : E) (j : J) :
    tensorEvaluation S B E baseMap ev j
        (liftAlgHom S B E baseMap ev localComul h a) =
      localComul j (ev j a) :=
  evaluation_liftFun S B E baseMap ev localComul h a j

end CrossBaseTensorDescent

/-! ## Quotient-indexed target specialization -/

namespace QuotientIndexedTensorDescent

universe uE uJ uS uB

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (S : J → Type uS) [∀ j, CommRing (S j)] [∀ j, Algebra R (S j)]
variable (B : J → Type uB) [∀ j, CommRing (B j)]
variable [∀ j, Algebra R (B j)] [∀ j, Algebra (S j) (B j)]
variable [∀ j, IsScalarTower R (S j) (B j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (ev : ∀ j, E →ₐ[R] B j)
variable (localComul : ∀ j, B j →ₐ[S j] B j ⊗[S j] B j)

/-- The canonical map from the global-base tensor square to the native
chart-base tensor square.  It evaluates both factors and then uses the two
canonical inclusions into `B_j ⊗[R/I_j] B_j`. -/
noncomputable def tensorEvaluation (j : J) :
    E ⊗[R] E →ₐ[R] B j ⊗[S j] B j :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : B j →ₐ[S j] B j ⊗[S j] B j).restrictScalars R |>.comp
      (ev j))
    ((Algebra.TensorProduct.includeRight : B j →ₐ[S j] B j ⊗[S j] B j).restrictScalars R |>.comp
      (ev j))
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem tensorEvaluation_tmul (j : J) (a b : E) :
    tensorEvaluation S B E ev j (a ⊗ₜ[R] b) = ev j a ⊗ₜ[S j] ev j b := by
  simp [tensorEvaluation]

/-- The native chart Hopf comultiplication, restricted only at the scalar
level from `R/I_j` to `R`. -/
noncomputable def localComulOverGlobalBase (j : J) :
    B j →ₐ[R] B j ⊗[S j] B j :=
  (localComul j).restrictScalars R

/-- Target-family effectivity for actual quotient-base chart tensors. -/
abbrev Effectivity : Prop :=
  TensorTargetDescent.Effectivity B (fun j ↦ B j ⊗[S j] B j) E ev
    (tensorEvaluation S B E ev) (localComulOverGlobalBase S B localComul)

/-- The quotient-indexed unique lift, once its honest target-family
effectivity theorem is proved. -/
noncomputable def liftAlgHom (h : Effectivity S B E ev localComul) :
    E →ₐ[R] E ⊗[R] E :=
  TensorTargetDescent.liftAlgHom B (fun j ↦ B j ⊗[S j] B j) E ev
    (tensorEvaluation S B E ev) (localComulOverGlobalBase S B localComul) h

@[simp]
theorem evaluation_liftAlgHom (h : Effectivity S B E ev localComul)
    (a : E) (j : J) :
    tensorEvaluation S B E ev j (liftAlgHom S B E ev localComul h a) =
      localComul j (ev j a) :=
  TensorTargetDescent.evaluation_liftAlgHom B
    (fun j ↦ B j ⊗[S j] B j) E ev (tensorEvaluation S B E ev)
      (localComulOverGlobalBase S B localComul) h a j

end QuotientIndexedTensorDescent

namespace TensorEqualizerDescent

universe uE uJ uB

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (B : J → Type uB) [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (ev : ∀ j, E →ₐ[R] B j)
variable (localComul : ∀ j, B j →ₐ[R] B j ⊗[R] B j)

/-- Tensor-square evaluation for an arbitrary indexed family of represented
charts.  In particular, the chart algebras need not arise from the old
common-base amalgamation pilot. -/
noncomputable def tensorEvaluation (j : J) :
    E ⊗[R] E →ₐ[R] B j ⊗[R] B j :=
  Algebra.TensorProduct.map (ev j) (ev j)

/-- The exact unique-lift assertion for an arbitrary indexed represented
diagram.  This is reusable for a quotient-indexed component diagram once its
common target `E` and chart evaluation maps have been constructed. -/
def Effectivity : Prop :=
  ∀ a : E, ∃! z : E ⊗[R] E, ∀ j : J,
    tensorEvaluation B E ev j z = localComul j (ev j a)

/-- The existence half of tensor descent: each coordinatewise
comultiplication family lies in the range of the diagonal tensor evaluations. -/
def ComultiplicationInRange : Prop :=
  ∀ a : E, ∃ z : E ⊗[R] E, ∀ j : J,
    tensorEvaluation B E ev j z = localComul j (ev j a)

/-- The uniqueness half of tensor descent: the diagonal tensor evaluations
are jointly injective. -/
def TensorEvaluationsJointlyInjective : Prop :=
  ∀ z w : E ⊗[R] E,
    (∀ j : J, tensorEvaluation B E ev j z = tensorEvaluation B E ev j w) →
      z = w

/-- Range plus joint injectivity is exactly the unique-lift condition. -/
theorem effectivity_of_inRange_of_jointlyInjective
    (hrange : ComultiplicationInRange B E ev localComul)
    (hinj : TensorEvaluationsJointlyInjective B E ev) :
    Effectivity B E ev localComul := by
  intro a
  obtain ⟨z, hz⟩ := hrange a
  refine ⟨z, hz, ?_⟩
  intro w hw
  exact hinj w z (fun j ↦ (hw j).trans (hz j).symm)

variable (h : Effectivity B E ev localComul)

/-- The unique tensor lift as a function. -/
noncomputable def liftFun (a : E) : E ⊗[R] E :=
  Classical.choose (h a)

theorem evaluation_liftFun (a : E) (j : J) :
    tensorEvaluation B E ev j (liftFun B E ev localComul h a) =
      localComul j (ev j a) :=
  (Classical.choose_spec (h a)).1 j

theorem liftFun_unique (a : E) (z : E ⊗[R] E)
    (hz : ∀ j : J,
      tensorEvaluation B E ev j z = localComul j (ev j a)) :
    z = liftFun B E ev localComul h a :=
  (Classical.choose_spec (h a)).2 z hz

/-- Unique tensor effectivity forces the lifted operation to be an algebra
homomorphism; no algebra laws are additional fields. -/
noncomputable def liftAlgHom : E →ₐ[R] E ⊗[R] E where
  toFun := liftFun B E ev localComul h
  map_one' := by
    symm
    apply liftFun_unique B E ev localComul h (1 : E)
    intro j
    simp [tensorEvaluation]
  map_mul' a b := by
    symm
    apply liftFun_unique B E ev localComul h (a * b)
    intro j
    rw [map_mul, evaluation_liftFun B E ev localComul h,
      evaluation_liftFun B E ev localComul h]
    simp
  map_zero' := by
    symm
    apply liftFun_unique B E ev localComul h (0 : E)
    intro j
    simp [tensorEvaluation]
  map_add' a b := by
    symm
    apply liftFun_unique B E ev localComul h (a + b)
    intro j
    rw [map_add, evaluation_liftFun B E ev localComul h,
      evaluation_liftFun B E ev localComul h]
    simp
  commutes' r := by
    symm
    apply liftFun_unique B E ev localComul h (algebraMap R E r)
    intro j
    simp [tensorEvaluation]

@[simp]
theorem evaluation_liftAlgHom (a : E) (j : J) :
    tensorEvaluation B E ev j (liftAlgHom B E ev localComul h a) =
      localComul j (ev j a) :=
  evaluation_liftFun B E ev localComul h a j

theorem tensorEvaluation_comp_liftAlgHom (j : J) :
    (tensorEvaluation B E ev j).comp (liftAlgHom B E ev localComul h) =
      (localComul j).comp (ev j) := by
  ext a
  exact evaluation_liftAlgHom B E ev localComul h a j

end TensorEqualizerDescent

namespace AE3RepresentedAmalgamPilot

variable (P : AE3RepresentedAmalgamPilot.{uR, uI, uA})

/-- The indexed family of actual local Hopf comultiplications. -/
noncomputable def localComulAlgHom (i : P.Index) :
    (P.localGroup i).Coord →ₐ[P.R]
      (P.localGroup i).Coord ⊗[P.R] (P.localGroup i).Coord :=
  (P.localGroup i).comulAlgHom

/-- Evaluation of the tensor square of the represented equalizer at one
chart. -/
noncomputable def tensorSquareEvaluation (i : P.Index) :
    P.Equalizer ⊗[P.R] P.Equalizer →ₐ[P.R]
      (P.localGroup i).Coord ⊗[P.R] (P.localGroup i).Coord :=
  TensorEqualizerDescent.tensorEvaluation
    (fun i ↦ (P.localGroup i).Coord) P.Equalizer P.equalizerEval i

@[simp]
theorem tensorSquareEvaluation_tmul (i : P.Index) (a b : P.Equalizer) :
    P.tensorSquareEvaluation i (a ⊗ₜ[P.R] b) = a.1 i ⊗ₜ[P.R] b.1 i := by
  simp [tensorSquareEvaluation, TensorEqualizerDescent.tensorEvaluation]

/-- The actual tensor-equalizer assertion needed by the coordinatewise
comultiplication.

For every compatible family `a`, the family `(Δ(aᵢ))ᵢ` has a unique
preimage in `E ⊗[R] E` under all tensor-square evaluations.  This is the
precise diagonal exactness statement not furnished by
`AlgHom.tensorEqualizerEquiv`: that API preserves one algebra equalizer after
tensoring by a flat algebra, but does not identify the diagonal family
`(Δ(aᵢ))ᵢ` with an element of `E ⊗ E`.  This condition is strictly about the
concrete diagram and does not postulate any Hopf operation on `E`. -/
def TensorSquareComultiplicationEffectivity : Prop :=
  TensorEqualizerDescent.Effectivity
    (fun i ↦ (P.localGroup i).Coord) P.Equalizer P.equalizerEval P.localComulAlgHom

variable (hΔ : P.TensorSquareComultiplicationEffectivity)

/-! The uniquely lifted comultiplication, specialized from the base-independent
constructor.  All algebra laws come from uniqueness. -/
noncomputable def descendedComulAlgHom :
    P.Equalizer →ₐ[P.R] P.Equalizer ⊗[P.R] P.Equalizer :=
  TensorEqualizerDescent.liftAlgHom
    (fun i ↦ (P.localGroup i).Coord) P.Equalizer P.equalizerEval P.localComulAlgHom hΔ

@[simp]
theorem tensorSquareEvaluation_descendedComulAlgHom
    (a : P.Equalizer) (i : P.Index) :
    P.tensorSquareEvaluation i (P.descendedComulAlgHom hΔ a) =
      Coalgebra.comul (R := P.R) (a.1 i) :=
  TensorEqualizerDescent.evaluation_liftAlgHom
    (fun i ↦ (P.localGroup i).Coord) P.Equalizer P.equalizerEval
      P.localComulAlgHom hΔ a i

/-- The canonical tensor-equalizer lift has the required local
comultiplication after every evaluation.  This is the algebra-map form of the
pointwise theorem above. -/
theorem tensorSquareEvaluation_comp_descendedComulAlgHom (i : P.Index) :
    (P.tensorSquareEvaluation i).comp (P.descendedComulAlgHom hΔ) =
      (P.localGroup i).comulAlgHom.comp (P.equalizerEval i) := by
  ext a
  exact P.tensorSquareEvaluation_descendedComulAlgHom hΔ a i

/-- The already constructed descended counit agrees with the local counit
after every canonical evaluation. -/
theorem counit_comp_equalizerEvaluation (i : P.Index) :
    (P.localGroup i).counitAlgHom.comp (P.equalizerEval i) =
      P.descendedCounit := by
  ext a
  rw [P.descendedCounit_eq i]
  rfl

/-- The already constructed descended antipode agrees with the local antipode
after every canonical evaluation. -/
theorem equalizerEvaluation_comp_descendedAntipode (i : P.Index) :
    (P.equalizerEval i).comp P.descendedAntipode =
      (AffineGroupPoints.antipodeAlgHom P.R (P.localGroup i).Coord).comp
        (P.equalizerEval i) := by
  ext a
  rfl

end AE3RepresentedAmalgamPilot

end VasiuICM
