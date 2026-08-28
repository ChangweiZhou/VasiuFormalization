import RequestProject.Verified.TameInvariantRetract

/-!
# Invariants of a tame finite action commute with base change

This file proves, over an arbitrary commutative base ring, that taking invariants of a
finite group action commutes with an arbitrary base change as soon as the group order is
invertible in the base:

> if `G` is a finite group acting on `B` by `A`-algebra automorphisms and `|G|` is
> invertible in `A`, then for every `A`-algebra `A'` the canonical map
> `A' ⊗[A] B^G → A' ⊗[A] B` is injective with image exactly the `G`-fixed part of
> `A' ⊗[A] B`.

Main declarations:

* `VasiuICM.Verified.baseChangeAction` — the induced action of `G` on `A' ⊗[A] B` by
  `A'`-algebra automorphisms;
* `VasiuICM.Verified.baseChangeMap` — the canonical `A'`-algebra map
  `A' ⊗[A] B^G → A' ⊗[A] B`;
* `VasiuICM.Verified.baseChangeMap_injective` — it is injective (no tameness needed:
  `B^G` is an `A`-module direct summand of `B` only when the action is tame, so this uses
  the Reynolds retraction as well);
* `VasiuICM.Verified.range_baseChangeMap_eq_fixed` — its image is exactly the fixed set,
  when `|G|` is invertible in `A`.

This is the base-change half of the finite-étale invariant input isolated in the project
as `VasiuICM.Conditional.TameFiniteEtaleInvariantPackage`, i.e. the "standard invariant
theory" step of §7 of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`,
Proposition `prop:downward-descent`): it is what makes the invariant algebra computable on
fibres, where the field-base theorem of
`RequestProject/Verified/TameFiniteEtaleInvariantFieldBase.lean` applies.
-/

universe u v w t

namespace VasiuICM
namespace Verified

open Algebra
open scoped TensorProduct

section BaseChange

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
variable [MulSemiringAction G B] [SMulCommClass G A B]

/-- **The base-changed action.**

A finite group acting on `B` by `A`-algebra automorphisms acts on `A' ⊗[A] B` by
`A'`-algebra automorphisms, through `1 ⊗ g`.

This is the base change of the finite-group action appearing in the invariant-theoretic
quotient step of §7 of `Vasiu_integral_models_streamlined.tex`. -/
noncomputable def baseChangeAction (A' : Type t) [CommRing A'] [Algebra A A'] :
    G →* ((A' ⊗[A] B) ≃ₐ[A'] (A' ⊗[A] B)) where
  toFun g := Algebra.TensorProduct.congr (AlgEquiv.refl (R := A') (A₁ := A'))
    (MulSemiringAction.toAlgEquiv A B g)
  map_one' := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' g h := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

variable (A' : Type t) [CommRing A'] [Algebra A A']

omit [Fintype G] in
@[simp]
theorem baseChangeAction_tmul (g : G) (a : A') (b : B) :
    baseChangeAction A' g (a ⊗ₜ[A] b) = a ⊗ₜ[A] (g • b) := rfl

variable (A B G)

/-- **The canonical comparison map for the invariants after base change.**

The `A'`-algebra map `A' ⊗[A] B^G → A' ⊗[A] B` induced by the inclusion of the invariant
subalgebra. -/
noncomputable def baseChangeMap :
    A' ⊗[A] (FixedPoints.subalgebra A B G) →ₐ[A'] A' ⊗[A] B :=
  Algebra.TensorProduct.map (AlgHom.id A' A') (FixedPoints.subalgebra A B G).val

omit [Fintype G] in
theorem baseChangeMap_tmul (a : A') (c : FixedPoints.subalgebra A B G) :
    baseChangeMap A B G A' (a ⊗ₜ[A] c) = a ⊗ₜ[A] (c : B) := rfl

omit [Fintype G] in
/-- The comparison map is the `lTensor` of the inclusion of the invariants. -/
theorem baseChangeMap_eq_lTensor (z : A' ⊗[A] (FixedPoints.subalgebra A B G)) :
    baseChangeMap A B G A' z
      = LinearMap.lTensor A' (FixedPoints.subalgebra A B G).val.toLinearMap z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Injectivity of the comparison map for a tame action.**

If `|G|` is invertible in `A`, the map `A' ⊗[A] B^G → A' ⊗[A] B` is injective, because the
Reynolds retraction makes `B^G` an `A`-module direct summand of `B`. -/
theorem baseChangeMap_injective (hcard : IsUnit (Fintype.card G : A)) :
    Function.Injective (baseChangeMap A B G A') := by
  obtain ⟨u, hu⟩ := hcard
  have hu' : ((u⁻¹ : Aˣ) : A) * (Fintype.card G : A) = 1 := by
    rw [← hu]; simp
  have hretract :
      (LinearMap.lTensor A' (reynolds A B G ((u⁻¹ : Aˣ) : A))) ∘ₗ
          (LinearMap.lTensor A' (FixedPoints.subalgebra A B G).val.toLinearMap)
        = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, reynolds_comp_val A B G _ hu', LinearMap.lTensor_id]
  intro x y hxy
  rw [baseChangeMap_eq_lTensor, baseChangeMap_eq_lTensor] at hxy
  have hx := LinearMap.congr_fun hretract x
  have hy := LinearMap.congr_fun hretract y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hx hy
  rw [← hx, ← hy, hxy]

/-- The `G`-average on `B`, as an `A`-linear map. -/
noncomputable def average : B →ₗ[A] B where
  toFun b := ∑ g : G, g • b
  map_add' x y := by simp [Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => smul_comm g a x

theorem lTensor_average (x : A' ⊗[A] B) :
    LinearMap.lTensor A' (average A B G) x = ∑ g : G, baseChangeAction A' g x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      show a ⊗ₜ[A] (∑ g : G, g • b) = ∑ g : G, baseChangeAction A' g (a ⊗ₜ[A] b)
      rw [TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun g _ => rfl
  | add x y hx hy =>
      rw [map_add, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => (map_add _ _ _).symm

omit [Fintype G] in
/-- The image of the comparison map consists of `G`-fixed elements.  No tameness is needed
for this inclusion. -/
theorem baseChangeMap_apply_fixed (z : A' ⊗[A] (FixedPoints.subalgebra A B G)) (g : G) :
    baseChangeAction A' g (baseChangeMap A B G A' z) = baseChangeMap A B G A' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => rw [baseChangeMap_tmul, baseChangeAction_tmul, c.2 g]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Invariants commute with base change for a tame finite action.**

If `|G|` is invertible in `A`, the image of `A' ⊗[A] B^G → A' ⊗[A] B` is exactly the set
of `G`-fixed elements of `A' ⊗[A] B` for the base-changed action.

Together with `VasiuICM.Verified.baseChangeMap_injective` this says that the invariants of
a tame finite group action are compatible with arbitrary base change — the property used
to compute the invariant algebra on fibres in the invariant-theoretic quotient step of §7
of `Vasiu_integral_models_streamlined.tex` (Lemma `lem:free-quotient`, Proposition
`prop:downward-descent`). -/
theorem range_baseChangeMap_eq_fixed (hcard : IsUnit (Fintype.card G : A)) :
    (Set.range (baseChangeMap A B G A')) = {x | ∀ g : G, baseChangeAction A' g x = x} := by
  obtain ⟨u, hu⟩ := hcard
  have hu' : ((u⁻¹ : Aˣ) : A) * (Fintype.card G : A) = 1 := by
    rw [← hu]; simp
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨z, rfl⟩ g
    exact baseChangeMap_apply_fixed A B G A' z g
  · intro x hx
    have hsum : ∑ g : G, baseChangeAction A' g x = (Fintype.card G : A) • x := by
      rw [Finset.sum_congr rfl (fun g _ => hx g)]
      simp [Finset.card_univ, ← Nat.cast_smul_eq_nsmul A]
    have hx' : ((u⁻¹ : Aˣ) : A) • (LinearMap.lTensor A' (average A B G) x) = x := by
      rw [lTensor_average, hsum, smul_smul, hu', one_smul]
    have hcomp : (FixedPoints.subalgebra A B G).val.toLinearMap ∘ₗ
        (reynolds A B G ((u⁻¹ : Aˣ) : A)) = ((u⁻¹ : Aˣ) : A) • (average A B G) := by
      ext b
      rfl
    refine ⟨LinearMap.lTensor A' (reynolds A B G ((u⁻¹ : Aˣ) : A)) x, ?_⟩
    rw [baseChangeMap_eq_lTensor, ← LinearMap.lTensor_comp_apply, hcomp,
      LinearMap.lTensor_smul, LinearMap.smul_apply]
    exact hx'

end BaseChange

end Verified
end VasiuICM
