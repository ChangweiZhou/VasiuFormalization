import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Flat base change for the kernel of a presentation

## Why this file exists

The production Messing branch needs smoothness of the torsor projection
`E -> A`.  What is available is smoothness after pulling back along the
projection itself (`MessingVectorExtension.smooth_selfPullback_snd`), so the
missing statement is faithfully flat **descent of smoothness**.

Mathlib supplies the two outer pieces of that descent —
`RingHom.FinitePresentation.codescendsAlong_faithfullyFlat` and the scheme-level
`MorphismProperty.DescendsAlong` framework — but not the inner one: flat base
change for `H^1(L)`.  Mathlib's `Algebra.Extension.tensorH1Cotangent` assumes
the map of presentations is formally etale, which covers localizations but not
a general flat base change.

This file proves the first stage that a flat base-change theorem for the
cotangent complex needs, and which is of independent interest: **the kernel of a
presentation commutes with flat base change of the base ring**.

## Contents

For `P : Algebra.Extension R S`, a flat `R`-algebra `T`, and the base-changed
presentation `P.baseChange : Extension T (T tensor_R S)`:

* `bcHom` — the canonical map of extensions `P -> P.baseChange`.
* `commRight`, and the resulting instance: the base-changed polynomial ring is
  flat over the original one.
* `bcKerMap` — the canonical comparison
  `P.baseChange.Ring tensor_{P.Ring} P.ker -> P.baseChange.ker`.
* `bcKerMap_injective` — proved from flatness of `P.baseChange.Ring` over
  `P.Ring` applied to the inclusion `P.ker -> P.Ring`.
* `bcKerMap_surjective` — proved from flat exactness of
  `P.ker -> P.Ring -> S` tensored with `T`.
* `bcOverBase` — the base-changed presentation reread as a presentation of the
  *original* base ring.  Same ring, same kernel, same cotangent module.
* `bcCotangentEquiv` — **the cotangent module of a presentation commutes with
  flat base change**, `I_S / I_S^2 = (T tensor_R S) tensor_S (I / I^2)`.

`bcKerMap_injective` and `bcKerMap_surjective` say
`J = (T tensor_R P.Ring) tensor_{P.Ring} I`, which is exactly hypothesis `H_2`
of Mathlib's `Algebra.Extension.tensorCotangent`.  That theorem is stated for
two extensions of a *common* base ring, which is why `bcOverBase` is needed:
`Extension.Cotangent` depends only on the ring and its kernel, so rereading the
base change as an extension of `R` changes nothing about the object while
making Mathlib's theorem applicable.

* `bcCotangentSpaceEquiv` — **the cotangent space commutes with base change**
  (no flatness needed: this is Kähler base change for the polynomial ring).

## Remaining stages of the descent

`bcCotangentEquiv` and `bcCotangentSpaceEquiv` are the two sides of the
cotangent complex.  Combining them with flatness of `S -> T tensor_R S` (so
that kernels commute with the tensor product) gives flat base change for
`H^1(L)`.  After that the endgame is short, because `Algebra.FormallySmooth` is
*defined* in Mathlib as `Projective A Omega[A/R]` together with
`Subsingleton (H1Cotangent R A)`:

* `Subsingleton` descends because `T` is faithfully flat over `R`, hence
  `T tensor_R S` is faithfully flat over `S`;
* `Projective` descends because `Omega` is finitely presented when `S` is, and
  for finitely presented modules projective is equivalent to flat, which
  descends;
* `FinitePresentation` descends by Mathlib's
  `RingHom.FinitePresentation.codescendsAlong_faithfullyFlat`.

That gives `Algebra.Smooth` descent, hence
`RingHom.Smooth.CodescendsAlong`, hence the scheme-level statement through
`HasRingHomProperty.descendsAlong`, hence `Smooth proj.left` for the Messing
torsor.
-/

universe u
open TensorProduct Algebra Algebra.Extension

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace VasiuICM
namespace FlatBaseChange

variable {R T S : Type u} [CommRing R] [CommRing T] [CommRing S]
  [Algebra R T] [Algebra R S]

/-- The canonical hom from an extension to its base change. -/
noncomputable def bcHom (P : Extension R S) :
    P.Hom (P.baseChange (T := T)) where
  toRingHom := (Algebra.TensorProduct.includeRight :
    P.Ring →ₐ[R] T ⊗[R] P.Ring).toRingHom
  toRingHom_algebraMap x := by
    show Algebra.TensorProduct.includeRight (algebraMap R P.Ring x) = _
    simp
    rfl
  algebraMap_toRingHom x := rfl

/-- The polynomial ring of the base change, as an algebra over the original
polynomial ring. -/
noncomputable def bcRingAlgebra (P : Extension R S) :
    Algebra P.Ring (P.baseChange (T := T)).Ring :=
  inferInstanceAs (Algebra P.Ring (T ⊗[R] P.Ring))

attribute [local instance] bcRingAlgebra

lemma bcHom_halg (P : Extension R S) :
    algebraMap P.Ring (P.baseChange (T := T)).Ring = (bcHom (T := T) P).toRingHom := rfl

/-- The base-changed kernel is the kernel of the base-changed structure map. -/
lemma bc_ker_eq (P : Extension R S) :
    (P.baseChange (T := T)).ker =
      RingHom.ker (Algebra.TensorProduct.map (AlgHom.id T T)
        (IsScalarTower.toAlgHom R P.Ring S)).toRingHom := rfl


section Flat

variable [Module.Flat R T] (P : Extension R S)

/-- The right-factor scalar action on a tensor product of algebras. -/
lemma rightAlgebra_smul_tmul {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (c : B) (a : A) (b : B) :
    c • (a ⊗ₜ[R] b : A ⊗[R] B) = a ⊗ₜ[R] (c * b) := by
  rw [Algebra.smul_def]
  show ((1 : A) ⊗ₜ[R] c) * (a ⊗ₜ[R] b) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Commuting the two factors of a tensor product of algebras, linearly over
the right-hand factor. -/
noncomputable def commRight (A B : Type*) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : (A ⊗[R] B) ≃ₗ[B] (B ⊗[R] A) :=
  { TensorProduct.comm R A B with
    map_smul' := fun c x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
          show TensorProduct.comm R A B (c • (a ⊗ₜ[R] b)) =
            c • TensorProduct.comm R A B (a ⊗ₜ[R] b)
          rw [rightAlgebra_smul_tmul]
          simp [TensorProduct.smul_tmul']
      | add x y hx hy =>
          show TensorProduct.comm R A B (c • (x + y)) =
            c • TensorProduct.comm R A B (x + y)
          rw [smul_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hx hy }

/-- The base-changed polynomial ring is flat over the original one. -/
instance : Module.Flat P.Ring (P.baseChange (T := T)).Ring := by
  show Module.Flat P.Ring (T ⊗[R] P.Ring)
  exact Module.Flat.of_linearEquiv (e := commRight (R := R) T P.Ring)

/-- The canonical comparison from the base change of the kernel. -/
noncomputable abbrev bcKerMap :
    (P.baseChange (T := T)).Ring ⊗[P.Ring] P.ker →ₗ[(P.baseChange (T := T)).Ring]
      (P.baseChange (T := T)).ker :=
  ((bcHom (T := T) P).mapKer (bcHom_halg P)).liftBaseChange
    (P.baseChange (T := T)).Ring

omit [Module.Flat R T] in
/-- Composing the comparison with the inclusion of the kernel gives the
canonical map into the base-changed polynomial ring. -/
lemma subtype_comp_bcKerMap :
    (P.baseChange (T := T)).ker.subtype ∘ₗ (bcKerMap (T := T) P) =
      ((Algebra.linearMap P.Ring (P.baseChange (T := T)).Ring).comp
        P.ker.subtype).liftBaseChange (P.baseChange (T := T)).Ring := by
  ext x
  simp only [bcKerMap]
  rfl

lemma bcKerMap_injective : Function.Injective (bcKerMap (T := T) P) := by
  have key : ∀ z,
      ((Algebra.linearMap P.Ring (P.baseChange (T := T)).Ring).comp
          P.ker.subtype).liftBaseChange (P.baseChange (T := T)).Ring z
        = (AlgebraTensorModule.rid P.Ring (P.baseChange (T := T)).Ring
            (P.baseChange (T := T)).Ring)
            (LinearMap.lTensor (P.baseChange (T := T)).Ring P.ker.subtype z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul q k => simp [Algebra.smul_def, mul_comm]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  have hinj : Function.Injective
      (((Algebra.linearMap P.Ring (P.baseChange (T := T)).Ring).comp
        P.ker.subtype).liftBaseChange (P.baseChange (T := T)).Ring) := by
    intro a b hab
    rw [key a, key b] at hab
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (M := (P.baseChange (T := T)).Ring) _ Subtype.val_injective
      ((AlgebraTensorModule.rid P.Ring (P.baseChange (T := T)).Ring
        (P.baseChange (T := T)).Ring).injective hab)
  intro a b hab
  apply hinj
  have h1 := congrArg (fun m => m a) (subtype_comp_bcKerMap (T := T) P)
  have h2 := congrArg (fun m => m b) (subtype_comp_bcKerMap (T := T) P)
  simp only [LinearMap.coe_comp, Function.comp_apply] at h1 h2
  rw [← h1, ← h2, hab]

omit [Module.Flat R T] in
lemma exists_bcKerMap_eq (z : T ⊗[R] P.ker) :
    ∃ w, ((bcKerMap (T := T) P w : (P.baseChange (T := T)).ker) :
        (P.baseChange (T := T)).Ring)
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

lemma bcKerMap_surjective : Function.Surjective (bcKerMap (T := T) P) := by
  rintro ⟨y, hy⟩
  have hex : Function.Exact
      (LinearMap.lTensor T (P.ker.subtype.restrictScalars R))
      (LinearMap.lTensor T ((Algebra.linearMap P.Ring S).restrictScalars R)) :=
    Module.Flat.lTensor_exact T (LinearMap.exact_subtype_ker_map _)
  have hy0 : LinearMap.lTensor T
      ((Algebra.linearMap P.Ring S).restrictScalars R) y = 0 := by
    exact hy
  obtain ⟨z, hz⟩ := (hex y).mp hy0
  obtain ⟨w, hw⟩ := exists_bcKerMap_eq (T := T) P z
  exact ⟨w, Subtype.ext (hw.trans hz)⟩

/-! ### The cotangent module under flat base change

`Algebra.Extension.tensorCotangent` is stated for two extensions of a *common*
base ring, so it does not literally apply to `P.baseChange`, which is an
extension of `T`.  But `Extension.Cotangent` depends only on the ring and its
kernel, so the base-changed extension can be reread as an extension of `R` with
the *same* underlying ring, kernel and cotangent module, and Mathlib's theorem
does apply to that. -/

/-- The base-changed extension, reread as an extension of the original base
ring.  Same ring, same kernel, same cotangent module. -/
noncomputable def bcOverBase (P : Extension R S) : Extension R (T ⊗[R] S) where
  Ring := (P.baseChange (T := T)).Ring
  algebra₂ := (P.baseChange (T := T)).algebra₂
  isScalarTower := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R T (T ⊗[R] S),
      IsScalarTower.algebraMap_eq R T (P.baseChange (T := T)).Ring,
      ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq T (P.baseChange (T := T)).Ring (T ⊗[R] S)])
  σ := (P.baseChange (T := T)).σ
  algebraMap_σ := (P.baseChange (T := T)).algebraMap_σ

omit [Module.Flat R T] in
@[simp] lemma bcOverBase_Ring (P : Extension R S) :
    (bcOverBase (T := T) P).Ring = (P.baseChange (T := T)).Ring := rfl

omit [Module.Flat R T] in
lemma bcOverBase_ker (P : Extension R S) :
    (bcOverBase (T := T) P).ker = (P.baseChange (T := T)).ker := rfl

/-- The reread base-changed ring, as an algebra over the original polynomial
ring. -/
noncomputable def bcOverBaseRingAlgebra (P : Extension R S) :
    Algebra P.Ring (bcOverBase (T := T) P).Ring :=
  inferInstanceAs (Algebra P.Ring (T ⊗[R] P.Ring))

attribute [local instance] bcOverBaseRingAlgebra

/-- The canonical hom into the reread base change. -/
noncomputable def bcHomR (P : Extension R S) : P.Hom (bcOverBase (T := T) P) where
  toRingHom := (Algebra.TensorProduct.includeRight :
    P.Ring →ₐ[R] T ⊗[R] P.Ring).toRingHom
  toRingHom_algebraMap x := by
    show Algebra.TensorProduct.includeRight (algebraMap R P.Ring x) = _
    simp
    rfl
  algebraMap_toRingHom x := rfl

omit [Module.Flat R T] in
lemma bcHomR_halg (P : Extension R S) :
    algebraMap P.Ring (bcOverBase (T := T) P).Ring = (bcHomR (T := T) P).toRingHom := rfl

/-- The kernel comparison for the reread base change is the same map, hence
bijective. -/
lemma bcKerMapR_bijective (P : Extension R S) :
    Function.Bijective
      (((bcHomR (T := T) P).mapKer (bcHomR_halg P)).liftBaseChange
        (bcOverBase (T := T) P).Ring) :=
  ⟨bcKerMap_injective P, bcKerMap_surjective P⟩

/-- **The cotangent module of a presentation commutes with flat base change.**
`I_S / I_S^2 = (T tensor_R S) tensor_S (I / I^2)`. -/
noncomputable def bcCotangentEquiv (P : Extension R S) :
    (T ⊗[R] S) ⊗[S] P.Cotangent ≃ₗ[T ⊗[R] S]
      (P.baseChange (T := T)).Cotangent :=
  Extension.tensorCotangent (bcHomR (T := T) P) (bcHomR_halg P)
    (bcKerMapR_bijective P)

end Flat


/-! ### The cotangent space under base change

This part needs no flatness: it is Kähler base change for the polynomial ring,
`Omega[(T tensor_R P.Ring) / T] = (T tensor_R P.Ring) tensor_{P.Ring} Omega[P.Ring / R]`,
combined with two cancellations.

The statement is deliberately phrased with the *explicit* tensor product
`T tensor_R P.Ring` rather than with `(P.baseChange).Ring`.  They are the same
type, but `Algebra.Extension` installs a generic
`Algebra R_0 P.Ring := Algebra.compHom ...` instance which, on
`(P.baseChange).Ring`, displaces the native `TensorProduct.leftAlgebra`.  The
two are definitionally equal, but unifying a `LinearEquiv` across them makes
`whnf` diverge, whereas the explicit phrasing elaborates in seconds. -/

section CotangentSpace

variable (P : Extension R S)

/-- The coordinate ring of the presentation acts on the base-changed base. -/
noncomputable def bcTargetAlgebra : Algebra P.Ring (T ⊗[R] S) :=
  ((algebraMap S (T ⊗[R] S)).comp (algebraMap P.Ring S)).toAlgebra

/-- The base-changed polynomial ring acts on the base-changed base. -/
noncomputable def bcRingTargetAlgebra : Algebra (T ⊗[R] P.Ring) (T ⊗[R] S) :=
  (P.baseChange (T := T)).algebra₂

attribute [local instance] bcTargetAlgebra bcRingTargetAlgebra

instance bcTargetTower : IsScalarTower P.Ring S (T ⊗[R] S) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance bcRingTargetTower : IsScalarTower P.Ring (T ⊗[R] P.Ring) (T ⊗[R] S) :=
  IsScalarTower.of_algebraMap_eq' rfl

instance bcRingTower : IsScalarTower R P.Ring (T ⊗[R] P.Ring) := by
  refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
  show algebraMap R (T ⊗[R] P.Ring) r = (1 : T) ⊗ₜ[R] algebraMap R P.Ring r
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

set_option maxHeartbeats 1000000 in
/-- **The cotangent space of a presentation commutes with base change.** -/
noncomputable def bcCotangentSpaceEquiv :
    (T ⊗[R] S) ⊗[S] P.CotangentSpace ≃ₗ[T ⊗[R] S]
      (T ⊗[R] S) ⊗[T ⊗[R] P.Ring] Ω[(T ⊗[R] P.Ring)⁄T] :=
  (AlgebraTensorModule.cancelBaseChange P.Ring S (T ⊗[R] S) (T ⊗[R] S)
      Ω[P.Ring⁄R]) ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange P.Ring (T ⊗[R] P.Ring) (T ⊗[R] S)
      (T ⊗[R] S) Ω[P.Ring⁄R]).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl (T ⊗[R] S) (T ⊗[R] S))
        (KaehlerDifferential.tensorKaehlerEquiv R T P.Ring (T ⊗[R] P.Ring))

set_option maxHeartbeats 400000 in
/-- The target of `bcCotangentSpaceEquiv` is the cotangent space of the
base-changed presentation. -/
lemma bcCotangentSpace_eq :
    ((P.baseChange (T := T)).CotangentSpace) =
      ((T ⊗[R] S) ⊗[T ⊗[R] P.Ring] Ω[(T ⊗[R] P.Ring)⁄T]) := rfl

end CotangentSpace

end FlatBaseChange
end VasiuICM
