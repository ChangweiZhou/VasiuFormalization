import RequestProject.Foundations.ExtensionFlatBaseChange
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The cotangent space of a base-changed presentation, bundled

`RequestProject/Foundations/ExtensionFlatBaseChange.lean` proves that the
kernel, the cotangent module and the cotangent space of a presentation all
commute with base change.  Its cotangent-space statement is phrased with the
*explicit* tensor product `T tensor_R P.Ring`, which is what made it
elaborate; stating it against `(P.baseChange).CotangentSpace` diverges.

Flat base change for `H^1(L)` needs the comparison in **bundled** form, as an
equivalence onto the cotangent space of an actual `Algebra.Extension`, because
`H^1` is the kernel of `Extension.cotangentComplex`.  This file supplies that.

## How the elaboration problem is avoided

Three things, all necessary:

* The base-changed presentation `bcExt` is built with **explicit fields**
  rather than by `Extension.baseChange`, so its `algebra_1` is the native
  tensor-product algebra instead of one reached by unfolding
  `Extension.ofSurjective`.
* `Algebra.TensorProduct.rightAlgebra` is **not** enabled globally here; only
  its instance for the base, `Algebra S (T tensor_R S)`, is installed
  (`bcBaseRightAlgebra`).  Enabling it for all pairs creates a second
  `Algebra P.Ring (T tensor_R P.Ring)` alongside the one Mathlib's proof
  introduces by `letI`, and typeclass search then diverges.
* The comparison is defined as Mathlib's canonical
  `(CotangentSpace.map f).liftBaseChange`, never as an equivalence between two
  differently-phrased types.  `Extension.CotangentSpace.map` accepts
  presentations over *different* base rings, which is exactly the
  configuration needed, so no rereading is required.

Inside the proof, the auxiliary fact about `tensorKaehlerEquiv` must be stated
in the same *mixed* phrasing the goal uses -- `tensorKaehlerEquiv` at
`T tensor_R P.Ring` but `D` at `(bcExt P).Ring` -- and applied with `erw`: the
two sides print identically but differ in instance arguments, so `rw` and
`simp` both fail to match.  Normalising the goal with `dsimp only [bcExt]`
instead is *not* a fix: it delta-expands the instances and then nothing
rewrites at all.  It is needed in `right_inv`, where the goal is already in the
explicit phrasing.

## Main declarations

* `bcExt` -- the base-changed presentation, explicit fields.
* `bcHomT` -- the canonical hom of presentations over `R -> T`.
* `bcCSMap` -- the bundled cotangent-space comparison.
* `bcExtCotangentSpaceEquiv` -- **it is an isomorphism**.
* `bcExtOverBase` -- `bcExt` reread over `R`, needed because
  `Extension.tensorCotangent` is stated for two presentations of a common base.
* `bcKerMapOB_injective`, `bcKerMapOB_surjective`, `bcExtCotangentEquiv` --
  the cotangent *module* against that presentation.
* `bcExtCotangentEquivT`, `bcExtH1CotangentEquiv` -- the conormal module and
  `H¹` comparisons phrased throughout against the actual `T`-extension.
* `smooth_of_smooth_baseChange` and
  `RingHom.Smooth.codescendsAlong_faithfullyFlat` -- faithfully flat descent
  of algebraic and ring-homomorphism smoothness.
* `smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact` -- the
  scheme-level fpqc descent instance.

## The representation caveat that was resolved

`bcExtCotangentEquiv` lands in `(bcExtOverBase P).Cotangent` while
`bcExtCotangentSpaceEquiv` lands in `(bcExt P).CotangentSpace`.  The two
cotangent modules are the same type -- `example : (bcExtOverBase P).Cotangent =
(bcExt P).Cotangent := rfl` is accepted -- but *retyping the bundled
equivalence* across them exhausts 400000 heartbeats, exactly like every other
cross-phrasing retyping in this development.  `bcExtCotangentEquivT` resolves
this by rebuilding the canonical conormal equivalence on `bcExt` itself;
`bcExtH1CotangentEquiv` then follows by the exact-kernel argument used in
Mathlib's `tensorH1Cotangent`.
-/

universe u
open TensorProduct Algebra Algebra.Extension
namespace VasiuICM.FlatBaseChange
variable {R T S : Type u} [CommRing R] [CommRing T] [CommRing S] [Algebra R T] [Algebra R S]

/-- The right-factor algebra structure, installed only for the base. -/
noncomputable def bcBaseRightAlgebra : Algebra S (T ⊗[R] S) :=
  Algebra.TensorProduct.rightAlgebra

attribute [local instance] bcBaseRightAlgebra

variable (P : Extension R S)

noncomputable abbrev bcMap : (T ⊗[R] P.Ring) →ₐ[T] (T ⊗[R] S) :=
  Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R P.Ring S)

lemma bcMap_surjective : Function.Surjective (bcMap (T := T) P) :=
  LinearMap.lTensor_surjective T
    (g := (IsScalarTower.toAlgHom R P.Ring S).toLinearMap) P.algebraMap_surjective

noncomputable def bcExtAlgebra : Algebra (T ⊗[R] P.Ring) (T ⊗[R] S) :=
  (bcMap (T := T) P).toAlgebra

attribute [local instance] bcExtAlgebra

noncomputable def bcExt : Extension T (T ⊗[R] S) where
  Ring := T ⊗[R] P.Ring
  algebra₂ := bcExtAlgebra P
  isScalarTower := IsScalarTower.of_algebraMap_eq' (bcMap (T := T) P).comp_algebraMap.symm
  σ x := (bcMap_surjective P x).choose
  algebraMap_σ x := (bcMap_surjective P x).choose_spec

/-- The canonical hom of presentations over `R ⟶ T`. -/
noncomputable def bcHomT : P.Hom (bcExt (T := T) P) where
  toRingHom := (Algebra.TensorProduct.includeRight :
    P.Ring →ₐ[R] T ⊗[R] P.Ring).toRingHom
  toRingHom_algebraMap x := by
    show Algebra.TensorProduct.includeRight (algebraMap R P.Ring x) = _
    simp
    rfl
  algebraMap_toRingHom x := rfl

set_option maxHeartbeats 200000 in
/-- The bundled cotangent-space comparison, defined as Mathlib's canonical
`liftBaseChange` map so that no cross-phrasing unification occurs. -/
noncomputable def bcCSMap :
    (T ⊗[R] S) ⊗[S] P.CotangentSpace →ₗ[T ⊗[R] S] (bcExt (T := T) P).CotangentSpace :=
  (Extension.CotangentSpace.map (bcHomT (T := T) P)).liftBaseChange (T ⊗[R] S)


set_option maxHeartbeats 200000 in
/-- Explicit inverse to the canonical bundled cotangent-space map. -/
noncomputable def bcCSInv :
    (bcExt (T := T) P).CotangentSpace →ₗ[T ⊗[R] S]
      (T ⊗[R] S) ⊗[S] P.CotangentSpace :=
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  LinearMap.liftBaseChange (T ⊗[R] S) (by
      refine LinearMap.liftBaseChange _ ?_ ∘ₗ
        (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring (T ⊗[R] P.Ring)).symm.toLinearMap
      exact (TensorProduct.mk _ _ _ 1).restrictScalars P.Ring ∘ₗ
        (TensorProduct.mk _ _ _ 1).restrictScalars P.Ring)

set_option maxHeartbeats 200000 in
theorem bcExt_tensorKaehlerEquiv_symm_D_includeRight (a : P.Ring) :
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring (T ⊗[R] P.Ring)).symm
      ((KaehlerDifferential.D T (bcExt (T := T) P).Ring)
        ((bcHomT (T := T) P).toRingHom a))
      = 1 ⊗ₜ KaehlerDifferential.D R P.Ring a := by
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  have h := KaehlerDifferential.tensorKaehlerEquiv_symm_D_tmul R T P.Ring (1 : T) a
  rw [map_one] at h
  exact h

set_option maxHeartbeats 200000 in
theorem bcCSInv_leftInverse : Function.LeftInverse (bcCSInv (T := T) P)
    (bcCSMap (T := T) P) := by
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  intro x
  change (LinearMap.liftBaseChange _ _ ∘ₗ LinearMap.liftBaseChange _ _) x =
    LinearMap.id (R := T ⊗[R] S) x
  congr 1
  ext : 4
  refine Derivation.liftKaehlerDifferential_unique
    (R := R) (S := P.Ring) (M := (T ⊗[R] S) ⊗[S] P.CotangentSpace) _ _ ?_
  ext a
  have this := bcExt_tensorKaehlerEquiv_symm_D_includeRight (T := T) P a
  simp
  erw [this]
  simp

set_option maxHeartbeats 200000 in
theorem bcCSMap_comp_kaehlerLift :
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  (((Extension.CotangentSpace.map (bcHomT (T := T) P)).liftBaseChange
      (T ⊗[R] S)).restrictScalars (T ⊗[R] P.Ring) ∘ₗ
    LinearMap.liftBaseChange (T ⊗[R] P.Ring)
      ((TensorProduct.mk S (T ⊗[R] S) P.CotangentSpace (1 : T ⊗[R] S)).restrictScalars P.Ring ∘ₗ
        (TensorProduct.mk P.Ring S (KaehlerDifferential R P.Ring) (1 : S)))) =
    ((TensorProduct.mk (T ⊗[R] P.Ring) (T ⊗[R] S)
      (KaehlerDifferential T (T ⊗[R] P.Ring)) (1 : T ⊗[R] S)) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring
        (T ⊗[R] P.Ring)).toLinearMap) := by
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  ext b
  simp; rfl

set_option maxHeartbeats 200000 in
theorem bcCSMap_comp_bcCSInv :
    bcCSMap (T := T) P ∘ₗ bcCSInv (T := T) P = LinearMap.id := by
  letI := (bcHomT (T := T) P).toRingHom.toAlgebra
  haveI : IsScalarTower R P.Ring (bcExt (T := T) P).Ring :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).toRingHom_algebraMap r).symm
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  haveI : Algebra.IsPushout R T P.Ring (T ⊗[R] P.Ring) := by
    infer_instance
  change LinearMap.liftBaseChange _ _ ∘ₗ LinearMap.liftBaseChange _ _ =
    LinearMap.id (R := T ⊗[R] S)
  ext a
  dsimp only [bcExt]
  dsimp
  obtain ⟨y, hy⟩ := (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring
    (T ⊗[R] P.Ring)).surjective (KaehlerDifferential.D T (T ⊗[R] P.Ring) a)
  simp only [one_smul, ← hy, LinearEquiv.symm_apply_apply]
  change (((Extension.CotangentSpace.map (bcHomT (T := T) P)).liftBaseChange
      (T ⊗[R] S)).restrictScalars (T ⊗[R] P.Ring) ∘ₗ
    LinearMap.liftBaseChange _ _) y = ((TensorProduct.mk _ _ _ 1) ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring
        (T ⊗[R] P.Ring)).toLinearMap) y
  exact LinearMap.congr_fun (bcCSMap_comp_kaehlerLift (T := T) P) y


theorem bcCSInv_rightInverse : Function.RightInverse (bcCSInv (T := T) P)
    (bcCSMap (T := T) P) := fun x => LinearMap.congr_fun (bcCSMap_comp_bcCSInv (T := T) P) x

set_option maxHeartbeats 200000 in
/-- The cotangent space commutes with base change, using separately checked inverse laws. -/
noncomputable def bcExtCotangentSpaceEquiv :
    (T ⊗[R] S) ⊗[S] P.CotangentSpace ≃ₗ[T ⊗[R] S] (bcExt (T := T) P).CotangentSpace :=
  { bcCSMap (T := T) P with
    invFun := bcCSInv (T := T) P
    left_inv := bcCSInv_leftInverse (T := T) P
    right_inv := bcCSInv_rightInverse (T := T) P }

/-! ### The cotangent module against `bcExt`

`Extension.tensorCotangent` is stated for two extensions of a common base
ring, so it is applied through `bcExtOverBase`, the same ring and the same
`algebra₂` reread over `R`.  `Extension.Cotangent` depends only on the ring and
its kernel, so `bcExtOverBase.Cotangent` and `bcExt.Cotangent` are the same
type. -/

section Cotangent

/-- The right-factor algebra, installed for this one pair only. -/
noncomputable def bcRingAlgebraT : Algebra P.Ring (T ⊗[R] P.Ring) :=
  Algebra.TensorProduct.rightAlgebra

noncomputable local instance bcRingAlgebraT' :
    Algebra P.Ring (bcExt (T := T) P).Ring :=
  bcRingAlgebraT (T := T) P

lemma bcHomT_halg :
    algebraMap P.Ring (T ⊗[R] P.Ring) = (bcHomT (T := T) P).toRingHom := rfl

lemma bcExtOverBase_algebraMap_eq :
    letI := bcExtAlgebra (T := T) P
    (algebraMap R (T ⊗[R] S))
      = (algebraMap (T ⊗[R] P.Ring) (T ⊗[R] S)).comp
          (algebraMap R (T ⊗[R] P.Ring)) := by
  letI := bcExtAlgebra (T := T) P
  ext r
  show algebraMap R (T ⊗[R] S) r
    = bcMap (T := T) P (algebraMap R (T ⊗[R] P.Ring) r)
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- `bcExt` reread as a presentation of the original base ring. -/
noncomputable def bcExtOverBase : Extension R (T ⊗[R] S) where
  Ring := T ⊗[R] P.Ring
  algebra₂ := bcExtAlgebra P
  isScalarTower := IsScalarTower.of_algebraMap_eq' (bcExtOverBase_algebraMap_eq P)
  σ x := (bcMap_surjective P x).choose
  algebraMap_σ x := (bcMap_surjective P x).choose_spec

lemma bcExtOverBase_ker : (bcExtOverBase (T := T) P).ker = (bcExt (T := T) P).ker := rfl

/-- The canonical hom into the reread presentation. -/
noncomputable def bcHomOB : P.Hom (bcExtOverBase (T := T) P) where
  toRingHom := (Algebra.TensorProduct.includeRight :
    P.Ring →ₐ[R] T ⊗[R] P.Ring).toRingHom
  toRingHom_algebraMap x := by
    show Algebra.TensorProduct.includeRight (algebraMap R P.Ring x) = _
    simp
    rfl
  algebraMap_toRingHom x := rfl

lemma bcHomOB_halg :
    algebraMap P.Ring (T ⊗[R] P.Ring) = (bcHomOB (T := T) P).toRingHom := rfl

section Flat

variable [Module.Flat R T]

/-- The reread base-changed ring, as an algebra over the original polynomial
ring. -/
noncomputable def bcRingAlgebraOB :
    Algebra P.Ring (bcExtOverBase (T := T) P).Ring :=
  inferInstanceAs (Algebra P.Ring (T ⊗[R] P.Ring))

attribute [local instance] bcRingAlgebraOB

instance : Module.Flat P.Ring (bcExtOverBase (T := T) P).Ring := by
  show Module.Flat P.Ring (T ⊗[R] P.Ring)
  exact Module.Flat.of_linearEquiv (e := commRight (R := R) T P.Ring)

omit [Module.Flat R T] in
lemma bcHomOB_halg' :
    algebraMap P.Ring (bcExtOverBase (T := T) P).Ring
      = (bcHomOB (T := T) P).toRingHom := rfl

/-- The kernel comparison for the reread base-changed presentation. -/
noncomputable abbrev bcKerMapOB :
    (bcExtOverBase (T := T) P).Ring ⊗[P.Ring] P.ker
      →ₗ[(bcExtOverBase (T := T) P).Ring] (bcExtOverBase (T := T) P).ker :=
  ((bcHomOB (T := T) P).mapKer (bcHomOB_halg' P)).liftBaseChange
    (bcExtOverBase (T := T) P).Ring

omit [Module.Flat R T] in
lemma subtype_comp_bcKerMapOB :
    (bcExtOverBase (T := T) P).ker.subtype ∘ₗ (bcKerMapOB (T := T) P) =
      ((Algebra.linearMap P.Ring (bcExtOverBase (T := T) P).Ring).comp
        P.ker.subtype).liftBaseChange (bcExtOverBase (T := T) P).Ring := by
  ext x
  simp only [bcKerMapOB]
  rfl

lemma bcKerMapOB_injective : Function.Injective (bcKerMapOB (T := T) P) := by
  have key : ∀ z,
      ((Algebra.linearMap P.Ring (bcExtOverBase (T := T) P).Ring).comp
          P.ker.subtype).liftBaseChange (bcExtOverBase (T := T) P).Ring z
        = (AlgebraTensorModule.rid P.Ring (bcExtOverBase (T := T) P).Ring
            (bcExtOverBase (T := T) P).Ring)
            (LinearMap.lTensor (bcExtOverBase (T := T) P).Ring
              P.ker.subtype z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q k => simp [Algebra.smul_def, mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hinj : Function.Injective
      (((Algebra.linearMap P.Ring (bcExtOverBase (T := T) P).Ring).comp
        P.ker.subtype).liftBaseChange (bcExtOverBase (T := T) P).Ring) := by
    intro a b hab
    rw [key a, key b] at hab
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (M := (bcExtOverBase (T := T) P).Ring) _ Subtype.val_injective
      ((AlgebraTensorModule.rid P.Ring (bcExtOverBase (T := T) P).Ring
        (bcExtOverBase (T := T) P).Ring).injective hab)
  intro a b hab
  apply hinj
  have h1 := congrArg (fun m => m a) (subtype_comp_bcKerMapOB (T := T) P)
  have h2 := congrArg (fun m => m b) (subtype_comp_bcKerMapOB (T := T) P)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h1 h2
  rw [← h1, ← h2, hab]

omit [Module.Flat R T] in
lemma exists_bcKerMapOB_eq (z : T ⊗[R] P.ker) :
    ∃ w, ((bcKerMapOB (T := T) P w : (bcExtOverBase (T := T) P).ker) :
        (bcExtOverBase (T := T) P).Ring)
      = LinearMap.lTensor T (P.ker.subtype.restrictScalars R) z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul t k =>
      refine ⟨(t ⊗ₜ[R] (1 : P.Ring)) ⊗ₜ[P.Ring] k, ?_⟩
      show ((t ⊗ₜ[R] (1 : P.Ring)) * ((1 : T) ⊗ₜ[R] (k : P.Ring)) :
        T ⊗[R] P.Ring) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp
  | add x y hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx + wy, by rw [map_add, map_add]; exact congrArg₂ (· + ·) hwx hwy⟩

lemma bcKerMapOB_surjective : Function.Surjective (bcKerMapOB (T := T) P) := by
  rintro ⟨y, hy⟩
  have hex : Function.Exact
      (LinearMap.lTensor T (P.ker.subtype.restrictScalars R))
      (LinearMap.lTensor T ((Algebra.linearMap P.Ring S).restrictScalars R)) :=
    Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map _)
  have hy0 : LinearMap.lTensor T
      ((Algebra.linearMap P.Ring S).restrictScalars R) y = 0 := hy
  obtain ⟨z, hz⟩ := (hex y).mp hy0
  obtain ⟨w, hw⟩ := exists_bcKerMapOB_eq (T := T) P z
  exact ⟨w, Subtype.ext (hw.trans hz)⟩

/-- **The cotangent module against the explicit base-changed presentation.** -/
noncomputable def bcExtCotangentEquiv :
    (T ⊗[R] S) ⊗[S] P.Cotangent ≃ₗ[T ⊗[R] S]
      (bcExtOverBase (T := T) P).Cotangent :=
  Extension.tensorCotangent (bcHomOB (T := T) P) (bcHomOB_halg' P)
    ⟨bcKerMapOB_injective P, bcKerMapOB_surjective P⟩

end Flat

end Cotangent

/-! ### Flat base change for `H¹` of the cotangent complex -/

section H1Cotangent

variable [Module.Flat R T]

noncomputable local instance bcRingAlgebraTForH1 :
    Algebra P.Ring (bcExt (T := T) P).Ring :=
  bcRingAlgebraT (T := T) P

/-- The scalar-extended base is flat over the original algebra. -/
instance bcBaseFlat : Module.Flat S (T ⊗[R] S) := by
  exact Module.Flat.of_linearEquiv (e := commRight (R := R) T S)

/-- The kernel comparison, phrased directly against the `T`-extension. -/
noncomputable abbrev bcKerMapT :
    (bcExt (T := T) P).Ring ⊗[P.Ring] P.ker
      →ₗ[(bcExt (T := T) P).Ring] (bcExt (T := T) P).ker :=
  ((bcHomT (T := T) P).mapKer (bcHomT_halg P)).liftBaseChange
    (bcExt (T := T) P).Ring

set_option maxHeartbeats 200000 in
lemma bcKerMapT_bijective : Function.Bijective (bcKerMapT (T := T) P) := by
  constructor
  · exact bcKerMapOB_injective P
  · exact bcKerMapOB_surjective P

noncomputable def bcTensorCotangentInvFun :
    (bcExt (T := T) P).Cotangent →+
      (T ⊗[R] S) ⊗[S] P.Cotangent :=
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  letI e := LinearEquiv.ofBijective (bcKerMapT (T := T) P)
    (bcKerMapT_bijective P)
  letI f' : (bcExt (T := T) P).ker →ₗ[(bcExt (T := T) P).Ring]
      (T ⊗[R] S) ⊗[S] P.Cotangent :=
    (LinearMap.liftBaseChange _
      ((TensorProduct.mk _ _ _ 1).restrictScalars _ ∘ₗ Extension.Cotangent.mk)) ∘ₗ
        e.symm.toLinearMap
  QuotientAddGroup.lift _ f' <| by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ fun _ _ ↦ add_mem
    clear x hx
    rintro a ha b -
    obtain ⟨x, hx⟩ := e.surjective ⟨a, ha⟩
    obtain rfl : (e x).1 = a := congr_arg Subtype.val hx
    obtain ⟨y, rfl⟩ := e.surjective b
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_coe, map_smul,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, f']
    clear hx ha
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, ZeroMemClass.coe_zero, zero_smul]
    | add x y _ _ =>
      simp only [map_add, Submodule.coe_add, add_smul, zero_add, *]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | add x y hx hy => simp only [LinearMap.map_add, smul_add, hx, hy, zero_add]
      | tmul c d =>
        simp only [LinearMap.liftBaseChange_tmul, LinearMap.coe_comp,
          SetLike.val_smul, LinearMap.coe_restrictScalars, Function.comp_apply,
          mk_apply, smul_eq_mul, e,
          LinearEquiv.ofBijective_apply]
        have h₂ : b.1 • Extension.Cotangent.mk d = 0 := by
          ext
          simp [Extension.Cotangent.smul_eq_zero_of_mem _ b.2]
        have hb :
            @SMul.smul (bcExt (T := T) P).Ring (T ⊗[R] S) _
                (algebraMap P.Ring (T ⊗[R] P.Ring) b.1)
                (c • (1 : T ⊗[R] S)) =
              @SMul.smul S (T ⊗[R] S) _
                (algebraMap P.Ring S b.1) (c • (1 : T ⊗[R] S)) := by
          rfl
        have hmove :
            (@SMul.smul S (T ⊗[R] S) _ (algebraMap P.Ring S b.1)
                (c • (1 : T ⊗[R] S))) ⊗ₜ[S] Extension.Cotangent.mk d =
              (c • (1 : T ⊗[R] S)) ⊗ₜ[S]
                (b.1 • Extension.Cotangent.mk d) := by
          calc
            _ = (c • (1 : T ⊗[R] S)) ⊗ₜ[S]
                ((algebraMap P.Ring S b.1) • Extension.Cotangent.mk d) :=
              TensorProduct.smul_tmul (R' := S) _ _ _
            _ = _ := by rw [algebraMap_smul S]
        rw [TensorProduct.smul_tmul', mul_smul,
          Extension.Hom.mapKer_apply_coe, ← bcHomT_halg P]
        change a •
          ((@SMul.smul (bcExt (T := T) P).Ring (T ⊗[R] S) _
              (algebraMap P.Ring (T ⊗[R] P.Ring) b.1)
              (c • (1 : T ⊗[R] S))) ⊗ₜ[S] Extension.Cotangent.mk d) = 0
        rw [hb, hmove, h₂, tmul_zero, smul_zero]

lemma bcTensorCotangentInvFun_smul_mk
    (x : (bcExt (T := T) P).Ring) (y : P.ker) :
    bcTensorCotangentInvFun (T := T) P
        (x • Extension.Cotangent.mk
          ⟨(bcHomT (T := T) P).toRingHom y,
            ((bcHomT (T := T) P).mapKer (bcHomT_halg P) y).2⟩) =
      x • 1 ⊗ₜ Extension.Cotangent.mk y := by
  letI := ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra
  haveI : IsScalarTower P.Ring S (T ⊗[R] S) := .of_algebraMap_eq' rfl
  haveI : IsScalarTower P.Ring (bcExt (T := T) P).Ring (T ⊗[R] S) :=
    .of_algebraMap_eq fun r ↦ ((bcHomT (T := T) P).algebraMap_toRingHom r).symm
  letI e := LinearEquiv.ofBijective (bcKerMapT (T := T) P)
    (bcKerMapT_bijective P)
  trans bcTensorCotangentInvFun (T := T) P
    (Extension.Cotangent.mk (bcKerMapT (T := T) P (x ⊗ₜ y)))
  · simp
    rfl
  change ((TensorProduct.mk _ _ _ 1).restrictScalars _ ∘ₗ
      Extension.Cotangent.mk).liftBaseChange _ (e.symm (e (x ⊗ₜ y))) = _
  rw [e.symm_apply_apply]
  simp

set_option maxHeartbeats 200000 in
/-- The cotangent-module comparison, phrased throughout against `bcExt`. -/
noncomputable def bcExtCotangentEquivT :
    (T ⊗[R] S) ⊗[S] P.Cotangent ≃ₗ[T ⊗[R] S]
      (bcExt (T := T) P).Cotangent where
  __ := (Extension.Cotangent.map (bcHomT (T := T) P)).liftBaseChange (T ⊗[R] S)
  invFun := bcTensorCotangentInvFun (T := T) P
  left_inv z := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y _ _ => simp only [map_add, *]
    | tmul a b =>
      obtain ⟨b, rfl⟩ := Extension.Cotangent.mk_surjective b
      obtain ⟨a, rfl⟩ := (bcExt (T := T) P).algebraMap_surjective a
      simp only [LinearMap.liftBaseChange_tmul, Extension.Cotangent.map_mk,
        Extension.Hom.toAlgHom_apply, algebraMap_smul]
      refine (bcTensorCotangentInvFun_smul_mk (T := T) P a b).trans ?_
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  right_inv z := by
    obtain ⟨z, rfl⟩ := Extension.Cotangent.mk_surjective z
    obtain ⟨z, rfl⟩ := (bcKerMapT_bijective (T := T) P).surjective z
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y _ _ => simp only [map_add, *]
    | tmul a b =>
      simp only [LinearMap.liftBaseChange_tmul, map_smul]
      simp [Extension.Hom.mapKer,
        bcTensorCotangentInvFun_smul_mk]

set_option maxHeartbeats 200000 in
/-- **Flat base change for the first homology of the cotangent complex.**

This is the flat-base-change analogue of Mathlib's
`Algebra.Extension.tensorH1Cotangent`.  In Mathlib's statement the base ring is
fixed and formal étaleness supplies the cotangent-space comparison.  Here the
base ring itself changes from `R` to `T`; `bcExtCotangentSpaceEquiv` is the
corresponding Kähler base-change isomorphism. -/
noncomputable def bcExtH1CotangentEquiv :
    (T ⊗[R] S) ⊗[S] P.H1Cotangent ≃ₗ[T ⊗[R] S]
      (bcExt (T := T) P).H1Cotangent := by
  refine .ofBijective
    ((Extension.H1Cotangent.map (bcHomT (T := T) P)).liftBaseChange (T ⊗[R] S)) ?_
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Module.Flat.lTensor_preserves_injective_linearMap _
      Extension.h1Cotangentι_injective
    apply (bcExtCotangentEquivT (T := T) P).injective
    simp only [map_zero]
    rw [← Extension.h1Cotangentι.map_zero, ← hx]
    change ((Extension.Cotangent.map (bcHomT (T := T) P)).liftBaseChange
        (T ⊗[R] S) ∘ₗ Extension.h1Cotangentι.baseChange (T ⊗[R] S)) x =
      (Extension.h1Cotangentι ∘ₗ _) x
    congr 1
    ext x
    simp
  · intro x
    have hexact : Function.Exact
        (Extension.h1Cotangentι.baseChange (T ⊗[R] S))
        (P.cotangentComplex.baseChange (T ⊗[R] S)) :=
      Module.Flat.lTensor_exact (T ⊗[R] S) (LinearMap.exact_subtype_ker_map _)
    obtain ⟨a, ha⟩ :=
      (hexact ((bcExtCotangentEquivT (T := T) P).symm x.1)).mp (by
        apply (bcExtCotangentSpaceEquiv (T := T) P).injective
        rw [LinearEquiv.map_zero, ← x.2]
        have hcomplex :
            (Extension.CotangentSpace.map (bcHomT (T := T) P)).liftBaseChange
                (T ⊗[R] S) ∘ₗ P.cotangentComplex.baseChange (T ⊗[R] S) =
              (bcExt (T := T) P).cotangentComplex ∘ₗ
                (Extension.Cotangent.map (bcHomT (T := T) P)).liftBaseChange
                  (T ⊗[R] S) := by
          ext y
          obtain ⟨y, rfl⟩ := Extension.Cotangent.mk_surjective y
          dsimp
          simp only [Extension.CotangentSpace.map_tmul, map_one,
            Extension.Hom.toAlgHom_apply, one_smul,
            Extension.cotangentComplex_mk]
        exact (DFunLike.congr_fun hcomplex _).trans
          (DFunLike.congr_arg (bcExt (T := T) P).cotangentComplex
            ((bcExtCotangentEquivT (T := T) P).apply_symm_apply x.1)))
    refine ⟨a, Subtype.ext (.trans ?_ ((LinearEquiv.eq_symm_apply _).mp ha))⟩
    change (Extension.h1Cotangentι ∘ₗ
        (Extension.H1Cotangent.map (bcHomT (T := T) P)).liftBaseChange
          (T ⊗[R] S)) _ =
      ((Extension.Cotangent.map (bcHomT (T := T) P)).liftBaseChange
          (T ⊗[R] S) ∘ₗ
        Extension.h1Cotangentι.baseChange (T ⊗[R] S)) _
    congr 1
    ext
    dsimp

end H1Cotangent

/-! ### Faithfully flat descent of smoothness -/

section SmoothDescent

variable [Module.FaithfullyFlat R T]

/-- The scalar-extended algebra is faithfully flat over the original algebra. -/
instance bcBaseFaithfullyFlat : Module.FaithfullyFlat S (T ⊗[R] S) := by
  exact Module.FaithfullyFlat.of_linearEquiv S (S ⊗[R] T)
    (commRight (R := R) T S)

set_option maxHeartbeats 200000 in
/-- **Smoothness descends along faithfully flat base change.** -/
theorem smooth_of_smooth_baseChange [Algebra.Smooth T (T ⊗[R] S)] :
    Algebra.Smooth R S := by
  haveI hfp : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat T

  haveI hflatOmegaBC :
      Module.Flat (T ⊗[R] S) ((T ⊗[R] S) ⊗[S] Ω[S⁄R]) := by
    exact Module.Flat.of_linearEquiv
      (e := KaehlerDifferential.tensorKaehlerEquiv R T S (T ⊗[R] S))
  haveI hflatOmega : Module.Flat S Ω[S⁄R] :=
    Module.Flat.of_flat_tensorProduct S Ω[S⁄R] (T ⊗[R] S)
  haveI hprojectiveOmega : Module.Projective S Ω[S⁄R] :=
    Module.Flat.projective_of_finitePresentation

  let Q := Algebra.Presentation.ofFinitePresentation R S
  let P : Extension R S := Q.toExtension
  haveI hPRingSmooth : Algebra.FormallySmooth R P.Ring := by
    change Algebra.FormallySmooth R
      (MvPolynomial (Fin (Algebra.Presentation.ofFinitePresentationVars R S)) R)
    infer_instance
  haveI hbcRingSmooth : Algebra.FormallySmooth T (bcExt (T := T) P).Ring := by
    change Algebra.FormallySmooth T
      (T ⊗[R] MvPolynomial
        (Fin (Algebra.Presentation.ofFinitePresentationVars R S)) R)
    exact Algebra.FormallySmooth.of_equiv
      (MvPolynomial.algebraTensorAlgEquiv R T).symm
  haveI hbcH1 : Subsingleton (bcExt (T := T) P).H1Cotangent :=
    (bcExt (T := T) P).equivH1CotangentOfFormallySmooth.subsingleton
  haveI htensorH1 : Subsingleton ((T ⊗[R] S) ⊗[S] P.H1Cotangent) :=
    (bcExtH1CotangentEquiv (T := T) P).subsingleton
  haveI hPH1 : Subsingleton P.H1Cotangent :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right (R := S)
      (M := T ⊗[R] S) (N := P.H1Cotangent)).mp inferInstance
  haveI hH1 : Subsingleton (Algebra.H1Cotangent R S) :=
    P.equivH1CotangentOfFormallySmooth.symm.subsingleton

  exact
    { formallySmooth :=
        { projective_kaehlerDifferential := hprojectiveOmega
          subsingleton_h1Cotangent := hH1 }
      finitePresentation := hfp }

end SmoothDescent

/-- Ring-theoretic smoothness codescends along faithfully flat maps. -/
theorem RingHom.Smooth.codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.Smooth RingHom.FaithfullyFlat := by
  refine RingHom.CodescendsAlong.mk
    RingHom.FaithfullyFlat RingHom.Smooth.propertyIsLocal.respectsIso ?_
  intro R S T _ _ _ _ _ hff hsmooth
  rw [RingHom.faithfullyFlat_algebraMap_iff] at hff
  rw [RingHom.smooth_algebraMap] at hsmooth ⊢
  exact smooth_of_smooth_baseChange (R := R) (T := S) (S := T)

open CategoryTheory AlgebraicGeometry

/-- Scheme-theoretic smoothness satisfies fpqc descent. -/
instance smooth_descendsAlong_surjective_inf_flat_inf_quasiCompact :
    MorphismProperty.DescendsAlong @Smooth
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  apply HasRingHomProperty.descendsAlong
    (P := @Smooth) (Q := RingHom.Smooth)
    (P' := @Surjective ⊓ @Flat) (Q' := RingHom.FaithfullyFlat)
    (fun {_ _} (f : Scheme.Hom _ _) h ↦ by
      have hle := IsLocalIso.le_of_isZariskiLocalAtSource (@Flat)
      exact ⟨h.2, hle _ _ f h.1⟩)
    (fun {_ _} f h ↦
      (flat_and_surjective_SpecMap_iff f).mp ⟨h.2, h.1⟩)
    RingHom.Smooth.codescendsAlong_faithfullyFlat

end VasiuICM.FlatBaseChange

#print axioms VasiuICM.FlatBaseChange.bcExtCotangentSpaceEquiv
#print axioms VasiuICM.FlatBaseChange.bcExtCotangentEquivT
#print axioms VasiuICM.FlatBaseChange.bcExtH1CotangentEquiv
#print axioms VasiuICM.FlatBaseChange.smooth_of_smooth_baseChange
