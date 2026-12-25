import Mathlib.Tactic.LinearCombination
import RequestProject.Concrete.AffineGroupPoints
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Hopf ideals and quotient Hopf algebras

This file implements **cluster 5A.1** of
`ARCHITECTURE_INVERSION_CLUSTER_5_SELECTION.md`: the generic theory of Hopf
ideals inside an already-defined affine group, and the quotient Hopf algebra
they cut out.

A Hopf ideal of a commutative Hopf `k`-algebra `A` is an ordinary ideal `I ⊆ A`
which is also a coideal and is stable under the antipode:

```text
Δ(I) ⊆ I ⊗ A + A ⊗ I,     ε(I) = 0,     S(I) ⊆ I.
```

Geometrically, `Spec (A/I)` is then a closed subgroup scheme of the affine group
`Spec A`.  The closed-subgroup objects themselves are built in
`RequestProject/Concrete/AffineClosedSubgroup.lean`; this file only builds the
algebra.

## What is proved here

* `VasiuICM.HopfIdeal` — the definition, with all three conditions.
* `VasiuICM.HopfIdeal.instBotHopfIdeal` and `VasiuICM.HopfIdeal.augmentation` —
  the two basic examples.  That the augmentation ideal `ker ε` really is a Hopf
  ideal is the main non-vacuity theorem of the file: the three conditions are
  genuinely proved, the comultiplication one from the `k`-module splitting
  `A = k·1 ⊕ ker ε`.
* `VasiuICM.HopfIdeal.sup` — Hopf ideals are closed under sums.
* the descended `comulQuot`, `counitQuot`, `antipodeQuot` on `A ⧸ I`, and the
  instances `Coalgebra`, `Bialgebra`, `HopfAlgebra` on the quotient, each axiom
  transported along the actual quotient surjection.  "The quotient is a Hopf
  algebra" is a theorem here, never a structure field.
* `VasiuICM.HopfIdeal.mkBialgHom : A →ₐc[k] A ⧸ I` with surjectivity.
* `VasiuICM.HopfIdeal.quotientAffineGroup : AffineGroupHopf k` — finite type is
  free, by `Algebra.FiniteType.of_surjective`.
* anti-vacuity beyond the trivial ideal: for the augmentation ideal of *any*
  affine group every `B`-point of the quotient maps to `1`, and the
  augmentation ideal of `𝔾ₘ` is nonzero, so the example is not `⊥` in disguise.

## Design notes

* `Δ(I) ⊆ I ⊗ A + A ⊗ I` is stated as membership in the join of the two
  *ranges* `I ⊗ A → A ⊗ A` and `A ⊗ I → A ⊗ A`, not as a span of a set: without
  flatness of `I` the maps `I ⊗ A → A ⊗ A` are not injective, and the range
  formulation is both the correct one and exactly what the quotient
  construction consumes.
* The `k`-linear subtype of the ideal must be taken as
  `(I.restrictScalars k).subtype`: `Ideal.subtype` is `A`-linear, so
  `TensorProduct.map` would otherwise tensor over `A`.
* Neither `counit_zero` nor `antipode_mem` was dropped.  `counit_zero` is not
  redundant: without it the unit ideal would qualify, and its quotient (the zero
  ring) admits no counit to a nonzero `k`.  `antipode_mem` is kept because it is
  part of the standard definition and, unlike `bialgHom_comp_antipode` for
  morphisms, it is *not* proved here from the remaining axioms: the classical
  "a closed submonoid scheme of a group scheme is a subgroup" argument needs
  finiteness hypotheses over a field which are unavailable over the arbitrary
  commutative base ring used throughout this development.
-/

namespace VasiuICM

universe u v w

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
open TensorProduct

section TensorSum

variable (k : Type u) {A : Type v} [CommRing k] [CommRing A] [Algebra k A]

/-- **The submodule `I ⊗ A + A ⊗ I` of `A ⊗[k] A`**, defined as the join of the
ranges of the two induced maps.

The range formulation matters: without flatness of `I` the canonical map
`I ⊗[k] A → A ⊗[k] A` need not be injective, so `I ⊗ A` cannot be treated as a
submodule of `A ⊗ A` in any other way. -/
noncomputable def idealTensorSum (I : Ideal A) : Submodule k (A ⊗[k] A) :=
  LinearMap.range
      (TensorProduct.map ((I.restrictScalars k).subtype) (LinearMap.id (R := k) (M := A)))
    ⊔ LinearMap.range
      (TensorProduct.map (LinearMap.id (R := k) (M := A)) ((I.restrictScalars k).subtype))

variable {k}

theorem tmul_mem_idealTensorSum_left {I : Ideal A} {a : A} (ha : a ∈ I) (b : A) :
    a ⊗ₜ[k] b ∈ idealTensorSum k I :=
  Submodule.mem_sup_left ⟨(⟨a, ha⟩ : (I.restrictScalars k)) ⊗ₜ[k] b, rfl⟩

theorem tmul_mem_idealTensorSum_right {I : Ideal A} (a : A) {b : A} (hb : b ∈ I) :
    a ⊗ₜ[k] b ∈ idealTensorSum k I :=
  Submodule.mem_sup_right ⟨a ⊗ₜ[k] (⟨b, hb⟩ : (I.restrictScalars k)), rfl⟩

theorem idealTensorSum_mono {I J : Ideal A} (h : I ≤ J) :
    idealTensorSum k I ≤ idealTensorSum k J := by
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact tmul_mem_idealTensorSum_left (h a.2) b
    | add p q hp hq => simpa using! Submodule.add_mem _ hp hq
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact tmul_mem_idealTensorSum_right a (h b.2)
    | add p q hp hq => simpa using! Submodule.add_mem _ hp hq

/-- **A map killing `I` kills `I ⊗ A + A ⊗ I` after tensoring with itself.**
This is the fact that makes the comultiplication descend to the quotient. -/
theorem map_map_eq_zero_of_mem_idealTensorSum {B : Type w} [CommRing B] [Algebra k B]
    {I : Ideal A} (f : A →ₐ[k] B) (hf : ∀ a ∈ I, f a = 0) {x : A ⊗[k] A}
    (hx : x ∈ idealTensorSum k I) :
    TensorProduct.map (f : A →ₗ[k] B) (f : A →ₗ[k] B) x = 0 := by
  have hsub : (f : A →ₗ[k] B) ∘ₗ ((I.restrictScalars k).subtype) = 0 := by
    ext a
    exact hf a.1 a.2
  have hle : idealTensorSum k I ≤ LinearMap.ker
      (TensorProduct.map (f : A →ₗ[k] B) (f : A →ₗ[k] B)) := by
    refine sup_le (LinearMap.range_le_ker_iff.mpr ?_) (LinearMap.range_le_ker_iff.mpr ?_)
    · rw [← TensorProduct.map_comp, hsub, LinearMap.comp_id, TensorProduct.map_zero_left]
    · rw [← TensorProduct.map_comp, hsub, LinearMap.comp_id, TensorProduct.map_zero_right]
  exact hle hx

/-- **The tensor-square quotient map has exactly the expected kernel.**

An element of `A ⊗[k] A` maps to zero in `(A/I) ⊗[k] (A/I)` if and
only if it belongs to `I ⊗ A + A ⊗ I`.  The reverse implication is the
right-exactness statement supplied by `TensorProduct.quotientTensorQuotientEquiv`;
it does not require a flatness hypothesis. -/
theorem mem_idealTensorSum_iff_map_quotient_eq_zero {I : Ideal A} {x : A ⊗[k] A} :
    x ∈ idealTensorSum k I ↔
      TensorProduct.map
        (Ideal.Quotient.mkₐ k I).toLinearMap
        (Ideal.Quotient.mkₐ k I).toLinearMap x = 0 := by
  constructor
  · exact map_map_eq_zero_of_mem_idealTensorSum (Ideal.Quotient.mkₐ k I)
      (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  · intro h
    let m : Submodule k A := I.restrictScalars k
    let E := TensorProduct.quotientTensorQuotientEquiv m m
    have hcomp : E.toLinearMap ∘ₗ TensorProduct.map m.mkQ m.mkQ =
        (idealTensorSum k I).mkQ := by
      ext a b
      rfl
    have hmap : TensorProduct.map m.mkQ m.mkQ x = 0 := h
    have hq : (idealTensorSum k I).mkQ x = 0 := by
      rw [← hcomp]
      exact congrArg E hmap
    exact (Submodule.Quotient.mk_eq_zero (p := idealTensorSum k I)).mp hq

/-- Multiplying a generator `a ⊗ b` with `a ∈ I` by an arbitrary element of
`A ⊗[k] A` stays inside `I ⊗ A + A ⊗ I`. -/
theorem mul_tmul_mem_idealTensorSum_left {I : Ideal A} (s : A ⊗[k] A) {a : A} (ha : a ∈ I)
    (b : A) : s * (a ⊗ₜ[k] b) ∈ idealTensorSum k I := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_idealTensorSum_left (I.mul_mem_left x ha) (y * b)
  | add p q hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq

/-- Multiplying a generator `a ⊗ b` with `b ∈ I` by an arbitrary element of
`A ⊗[k] A` stays inside `I ⊗ A + A ⊗ I`. -/
theorem mul_tmul_mem_idealTensorSum_right {I : Ideal A} (s : A ⊗[k] A) (a : A) {b : A}
    (hb : b ∈ I) : s * (a ⊗ₜ[k] b) ∈ idealTensorSum k I := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_idealTensorSum_right (x * a) (I.mul_mem_left y hb)
  | add p q hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq

/-- Elements of the image of `I ⊗[k] A` stay in `I ⊗ A + A ⊗ I` after
multiplication by an arbitrary element of `A ⊗[k] A`. -/
theorem mul_mapLeft_mem_idealTensorSum {I : Ideal A} (s : A ⊗[k] A)
    (u : (I.restrictScalars k) ⊗[k] A) :
    s * (TensorProduct.map ((I.restrictScalars k).subtype) (LinearMap.id (R := k) (M := A)) u)
      ∈ idealTensorSum k I := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    exact mul_tmul_mem_idealTensorSum_left s a.2 b
  | add p q hp hq => rw [map_add, mul_add]; exact Submodule.add_mem _ hp hq

/-- Elements of the image of `A ⊗[k] I` stay in `I ⊗ A + A ⊗ I` after
multiplication by an arbitrary element of `A ⊗[k] A`. -/
theorem mul_mapRight_mem_idealTensorSum {I : Ideal A} (s : A ⊗[k] A)
    (u : A ⊗[k] (I.restrictScalars k)) :
    s * (TensorProduct.map (LinearMap.id (R := k) (M := A)) ((I.restrictScalars k).subtype) u)
      ∈ idealTensorSum k I := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    exact mul_tmul_mem_idealTensorSum_right s a b.2
  | add p q hp hq => rw [map_add, mul_add]; exact Submodule.add_mem _ hp hq

/-- **`I ⊗ A + A ⊗ I` is an ideal of `A ⊗[k] A`**, not merely a `k`-submodule:
it is stable under multiplication by arbitrary elements.

This is what lets the coideal condition propagate from a set of generators to
the ideal they generate, and it is the key step in showing that the image of a
Hopf ideal under a bialgebra homomorphism is again a Hopf ideal. -/
theorem mul_mem_idealTensorSum {I : Ideal A} (s : A ⊗[k] A) {t : A ⊗[k] A}
    (ht : t ∈ idealTensorSum k I) : s * t ∈ idealTensorSum k I := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp ht
  obtain ⟨u₁, rfl⟩ := ht₁
  obtain ⟨u₂, rfl⟩ := ht₂
  rw [mul_add]
  exact Submodule.add_mem _ (mul_mapLeft_mem_idealTensorSum s u₁)
    (mul_mapRight_mem_idealTensorSum s u₂)

/-- Transport of the image of `I ⊗[k] B` along `g ⊗ g`. -/
theorem mapLeft_map_mem_idealTensorSum {B : Type w} [CommRing B] [Algebra k B]
    {I : Ideal B} {J : Ideal A} (g : B →ₗ[k] A) (hg : ∀ b ∈ I, g b ∈ J)
    (u : (I.restrictScalars k) ⊗[k] B) :
    TensorProduct.map g g
        (TensorProduct.map ((I.restrictScalars k).subtype) (LinearMap.id (R := k) (M := B)) u)
      ∈ idealTensorSum k J := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact tmul_mem_idealTensorSum_left (hg a.1 a.2) (g b)
  | add p q hp hq => rw [map_add, map_add]; exact Submodule.add_mem _ hp hq

/-- Transport of the image of `B ⊗[k] I` along `g ⊗ g`. -/
theorem mapRight_map_mem_idealTensorSum {B : Type w} [CommRing B] [Algebra k B]
    {I : Ideal B} {J : Ideal A} (g : B →ₗ[k] A) (hg : ∀ b ∈ I, g b ∈ J)
    (u : B ⊗[k] (I.restrictScalars k)) :
    TensorProduct.map g g
        (TensorProduct.map (LinearMap.id (R := k) (M := B)) ((I.restrictScalars k).subtype) u)
      ∈ idealTensorSum k J := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact tmul_mem_idealTensorSum_right (g a) (hg b.1 b.2)
  | add p q hp hq => rw [map_add, map_add]; exact Submodule.add_mem _ hp hq

/-- **`I ⊗ B + B ⊗ I` maps into `J ⊗ A + A ⊗ J`** under `g ⊗ g` as soon as the
`k`-linear map `g` carries `I` into `J`.  This is the transport statement used
to push the coideal condition forward along a bialgebra homomorphism. -/
theorem map_map_mem_idealTensorSum {B : Type w} [CommRing B] [Algebra k B]
    {I : Ideal B} {J : Ideal A} (g : B →ₗ[k] A) (hg : ∀ b ∈ I, g b ∈ J)
    {x : B ⊗[k] B} (hx : x ∈ idealTensorSum k I) :
    TensorProduct.map g g x ∈ idealTensorSum k J := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u₁, rfl⟩ := ht₁
  obtain ⟨u₂, rfl⟩ := ht₂
  rw [map_add]
  exact Submodule.add_mem _ (mapLeft_map_mem_idealTensorSum g hg u₁)
    (mapRight_map_mem_idealTensorSum g hg u₂)

end TensorSum

/-! ## Hopf ideals -/

/-- **A Hopf ideal of a commutative Hopf `k`-algebra `A`.**

An ordinary ideal which is a coideal (`comul_mem`, `counit_zero`) and is stable
under the antipode (`antipode_mem`).  Its quotient is again a Hopf algebra
(proved below), i.e. `Spec (A/I)` is a closed subgroup scheme of `Spec A`. -/
structure HopfIdeal (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] where
  /-- The underlying ordinary ideal. -/
  toIdeal : Ideal A
  /-- `Δ(I) ⊆ I ⊗ A + A ⊗ I`: the ideal is a coideal for the comultiplication. -/
  comul_mem : ∀ a ∈ toIdeal, Coalgebra.comul (R := k) a ∈ idealTensorSum k toIdeal
  /-- `ε(I) = 0`: the closed subscheme contains the identity section. -/
  counit_zero : ∀ a ∈ toIdeal, Coalgebra.counit (R := k) a = 0
  /-- `S(I) ⊆ I`: the closed subscheme is stable under inversion. -/
  antipode_mem : ∀ a ∈ toIdeal, HopfAlgebra.antipode k a ∈ toIdeal

namespace HopfIdeal

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [HopfAlgebra k A]

instance : SetLike (HopfIdeal k A) A where
  coe I := I.toIdeal
  coe_injective := by
    rintro ⟨I, _, _, _⟩ ⟨J, _, _, _⟩ h
    have : I = J := SetLike.coe_injective h
    subst this
    rfl

@[simp] theorem mem_toIdeal {I : HopfIdeal k A} {a : A} : a ∈ I.toIdeal ↔ a ∈ I := Iff.rfl

theorem ext {I J : HopfIdeal k A} (h : I.toIdeal = J.toIdeal) : I = J := by
  cases I
  cases J
  subst h
  rfl

/-! ### The trivial Hopf ideal -/

/-- **The zero ideal is a Hopf ideal** — the closed subgroup is all of `G`. -/
instance : Bot (HopfIdeal k A) where
  bot :=
    { toIdeal := ⊥
      comul_mem := by
        intro a ha
        rw [Ideal.mem_bot.mp ha]
        simp
      counit_zero := by
        intro a ha
        rw [Ideal.mem_bot.mp ha]
        simp
      antipode_mem := by
        intro a ha
        rw [Ideal.mem_bot.mp ha]
        simp }

@[simp] theorem bot_toIdeal : (⊥ : HopfIdeal k A).toIdeal = ⊥ := rfl

/-! ### The augmentation ideal -/

/-- **The augmentation ideal `ker ε`** of a commutative Hopf algebra, as an
ordinary ideal.  Geometrically this is the ideal of the identity section. -/
def augmentationIdeal (k : Type u) (A : Type v) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    Ideal A :=
  RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom

@[simp]
theorem mem_augmentationIdeal {a : A} :
    a ∈ augmentationIdeal k A ↔ Coalgebra.counit (R := k) a = 0 := Iff.rfl

/-- **The kernel of a surjective morphism of commutative Hopf algebras is a
Hopf ideal.**

Surjectivity is used exactly in the coideal proof: the first isomorphism
theorem identifies the target with `A / ker f`, and right exactness of tensor
products then identifies the tensor-square kernel with
`ker f ⊗ A + A ⊗ ker f`. -/
noncomputable def kerOfSurjective {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f) : HopfIdeal k A where
  toIdeal := RingHom.ker (f : A →ₐ[k] B).toRingHom
  comul_mem := by
    intro a ha
    apply mem_idealTensorSum_iff_map_quotient_eq_zero.mpr
    let q : A →ₐ[k] A ⧸
        (RingHom.ker (f : A →ₐ[k] B).toRingHom) :=
      Ideal.Quotient.mkₐ k (RingHom.ker (f : A →ₐ[k] B).toRingHom)
    let e : (A ⧸ (RingHom.ker (f : A →ₐ[k] B).toRingHom)) ≃ₐ[k] B :=
      Ideal.quotientKerAlgEquivOfSurjective (f := (f : A →ₐ[k] B)) hf
    let z := TensorProduct.map q.toLinearMap q.toLinearMap
      (Coalgebra.comul (R := k) a)
    have heq : e.toLinearMap.comp q.toLinearMap =
        f.toCoalgHom.toLinearMap := by
      ext x
      exact Ideal.quotientKerAlgEquivOfSurjective_mk hf x
    have hz : TensorProduct.map e.toLinearMap e.toLinearMap z = 0 := by
      rw [show TensorProduct.map e.toLinearMap e.toLinearMap z =
          TensorProduct.map (e.toLinearMap.comp q.toLinearMap)
            (e.toLinearMap.comp q.toLinearMap) (Coalgebra.comul (R := k) a) by
        exact TensorProduct.map_map _ _ _ _ _]
      rw [heq]
      have hcm := LinearMap.congr_fun
        (CoalgHomClass.map_comp_comul (R := k) f) a
      simp only [LinearMap.comp_apply, LinearMap.coe_coe] at hcm
      change TensorProduct.map f.toCoalgHom.toLinearMap
          f.toCoalgHom.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (f a) at hcm
      rw [hcm, show f a = 0 from ha]
      simp
    have hinjective : Function.Injective
        (TensorProduct.map e.toLinearMap e.toLinearMap) := by
      intro x y hxy
      have hback := congrArg
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) hxy
      have hrecover (z : (A ⧸ RingHom.ker (f : A →ₐ[k] B).toRingHom) ⊗[k]
          (A ⧸ RingHom.ker (f : A →ₐ[k] B).toRingHom)) :
          TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
              (TensorProduct.map e.toLinearMap e.toLinearMap z) = z := by
        induction z using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
        | add a b ha hb =>
          simp only [map_add]
          rw [ha, hb]
      rw [hrecover x, hrecover y] at hback
      exact hback
    exact hinjective (by simpa [z] using! hz)
  counit_zero := by
    intro a ha
    have hc := LinearMap.congr_fun
      (CoalgHomClass.counit_comp (R := k) f) a
    simp only [LinearMap.comp_apply, LinearMap.coe_coe] at hc
    rw [show f a = 0 from ha] at hc
    simpa using! hc.symm
  antipode_mem := by
    intro a ha
    change (f : A →ₐ[k] B) (HopfAlgebra.antipode k a) = 0
    have hS := LinearMap.congr_fun (bialgHom_comp_antipode (R := k) f) a
    simp only [LinearMap.comp_apply] at hS
    calc
      (f : A →ₐ[k] B) (HopfAlgebra.antipode k a) =
          HopfAlgebra.antipode k ((f : A →ₐ[k] B) a) := by simpa using! hS
      _ = 0 := by
        rw [show (f : A →ₐ[k] B) a = 0 from ha]
        exact map_zero (HopfAlgebra.antipode k)

@[simp]
theorem kerOfSurjective_toIdeal {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f) :
    (kerOfSurjective f hf).toIdeal =
      RingHom.ker (f : A →ₐ[k] B).toRingHom := rfl

/-- The `k`-linear projection `a ↦ a - ε(a)·1` of `A` onto its augmentation
ideal.  It is the projection attached to the splitting `A = k·1 ⊕ ker ε`, and it
is what proves that the augmentation ideal is a coideal. -/
noncomputable def augProj (k : Type u) (A : Type v) [CommRing k] [CommRing A] [HopfAlgebra k A] :
    A →ₗ[k] (augmentationIdeal k A).restrictScalars k :=
  LinearMap.codRestrict _
    (LinearMap.id - (Algebra.linearMap k A) ∘ₗ (Coalgebra.counit (R := k) (A := A)))
    (by
      intro a
      show Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
      simp)

@[simp]
theorem augProj_coe (a : A) :
    ((augProj k A a : (augmentationIdeal k A).restrictScalars k) : A)
      = a - algebraMap k A (Coalgebra.counit (R := k) a) := rfl

/-- **The augmentation ideal is a Hopf ideal.**

This is the file's main non-vacuity theorem: all three conditions have real
content.  `ε(I) = 0` is the definition, `S(I) ⊆ I` is
`HopfAlgebra.counit_antipode`, and the coideal condition comes from the
splitting `A = k·1 ⊕ ker ε`: writing `Δ a = (p ⊗ id)(Δ a) + 1 ⊗ a` with
`p a = a - ε(a)·1` exhibits `Δ a` in `I ⊗ A + A ⊗ I` for `a ∈ I`. -/
noncomputable def augmentation (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] : HopfIdeal k A where
  toIdeal := augmentationIdeal k A
  comul_mem := by
    intro a ha
    -- `A = k·1 ⊕ ker ε` as `k`-modules, applied in the left tensor factor
    have hsplit : ∀ t : A ⊗[k] A,
        t = TensorProduct.map
              (((augmentationIdeal k A).restrictScalars k).subtype ∘ₗ augProj k A)
              (LinearMap.id (R := k) (M := A)) t
            + TensorProduct.map ((Algebra.linearMap k A) ∘ₗ Coalgebra.counit)
              (LinearMap.id (R := k) (M := A)) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        show x ⊗ₜ[k] y = (x - algebraMap k A (Coalgebra.counit (R := k) x)) ⊗ₜ[k] y
          + (algebraMap k A (Coalgebra.counit (R := k) x)) ⊗ₜ[k] y
        rw [← TensorProduct.add_tmul, sub_add_cancel]
      | add p q hp hq =>
        rw [map_add, map_add, add_add_add_comm]
        exact congrArg₂ (· + ·) hp hq
    -- the `k·1` part of `Δ a` is `1 ⊗ a`
    have hcounit : ∀ t : A ⊗[k] A,
        TensorProduct.map ((Algebra.linearMap k A) ∘ₗ Coalgebra.counit)
            (LinearMap.id (R := k) (M := A)) t
          = TensorProduct.map (Algebra.linearMap k A) (LinearMap.id (R := k) (M := A))
              (LinearMap.rTensor A (Coalgebra.counit (R := k) (A := A)) t) := by
      intro t
      rw [LinearMap.rTensor]
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl
      | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    -- the `ker ε` part lies in `I ⊗ A`
    have hleft : ∀ t : A ⊗[k] A,
        TensorProduct.map
            (((augmentationIdeal k A).restrictScalars k).subtype ∘ₗ augProj k A)
            (LinearMap.id (R := k) (M := A)) t
          ∈ idealTensorSum k (augmentationIdeal k A) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact tmul_mem_idealTensorSum_left (augProj k A x).2 y
      | add p q hp hq => simpa using! Submodule.add_mem _ hp hq
    rw [hsplit (Coalgebra.comul (R := k) a), hcounit, Coalgebra.rTensor_counit_comul]
    refine Submodule.add_mem _ (hleft _) ?_
    show TensorProduct.map (Algebra.linearMap k A) (LinearMap.id (R := k) (M := A))
        ((1 : k) ⊗ₜ[k] a) ∈ _
    rw [TensorProduct.map_tmul]
    simpa using! tmul_mem_idealTensorSum_right (1 : A) ha
  counit_zero := fun _ ha => ha
  antipode_mem := by
    intro a ha
    show Coalgebra.counit (R := k) (HopfAlgebra.antipode k a) = 0
    rw [HopfAlgebra.counit_antipode]
    exact ha

@[simp]
theorem augmentation_toIdeal (k : Type u) (A : Type v) [CommRing k] [CommRing A]
    [HopfAlgebra k A] : (augmentation k A).toIdeal = augmentationIdeal k A := rfl

/-! ### Sums of Hopf ideals -/

/-- **The sum of two Hopf ideals is a Hopf ideal.**  Geometrically this is the
scheme-theoretic intersection of the two closed subgroups. -/
noncomputable def sup (I J : HopfIdeal k A) : HopfIdeal k A where
  toIdeal := I.toIdeal ⊔ J.toIdeal
  comul_mem := by
    intro a ha
    refine Submodule.mem_sup.mp ha |>.elim fun x hx => ?_
    obtain ⟨hxI, y, hyJ, rfl⟩ := hx
    rw [map_add]
    exact Submodule.add_mem _
      (idealTensorSum_mono le_sup_left (I.comul_mem x hxI))
      (idealTensorSum_mono le_sup_right (J.comul_mem y hyJ))
  counit_zero := by
    intro a ha
    refine Submodule.mem_sup.mp ha |>.elim fun x hx => ?_
    obtain ⟨hxI, y, hyJ, rfl⟩ := hx
    rw [map_add, I.counit_zero x hxI, J.counit_zero y hyJ, add_zero]
  antipode_mem := by
    intro a ha
    refine Submodule.mem_sup.mp ha |>.elim fun x hx => ?_
    obtain ⟨hxI, y, hyJ, rfl⟩ := hx
    rw [map_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (I.antipode_mem x hxI))
      (Submodule.mem_sup_right (J.antipode_mem y hyJ))

/-! ### Images of Hopf ideals under bialgebra homomorphisms -/

section Image

variable (k)

/-- **The ideal of elements whose comultiplication lies in `J ⊗ A + A ⊗ J`.**

This is an honest *ideal* of `A`, not merely a `k`-submodule, because `Δ` is an
algebra homomorphism and `J ⊗ A + A ⊗ J` is an ideal of `A ⊗[k] A`
(`mul_mem_idealTensorSum`).  Consequently the coideal condition only has to be
checked on a generating set of an ideal. -/
noncomputable def comulPreimageIdeal (J : Ideal A) : Ideal A where
  carrier := {a : A | Coalgebra.comul (R := k) a ∈ idealTensorSum k J}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero]
    exact Submodule.zero_mem _
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, smul_eq_mul] at *
    have hmul : Coalgebra.comul (R := k) (c * a)
        = Coalgebra.comul (R := k) c * Coalgebra.comul (R := k) a := by
      simp
    rw [hmul]
    exact mul_mem_idealTensorSum _ ha

variable {k}

@[simp]
theorem mem_comulPreimageIdeal {J : Ideal A} {a : A} :
    a ∈ comulPreimageIdeal k J ↔ Coalgebra.comul (R := k) a ∈ idealTensorSum k J :=
  Iff.rfl

/-- **The image of a Hopf ideal under a homomorphism of Hopf algebras is a Hopf
ideal.**

If `f : B →ₐc[k] A` and `I` is a Hopf ideal of `B`, then the ideal of `A`
generated by `f(I)` satisfies all three Hopf-ideal conditions.  All three are
*proved*, using respectively `map_map_mem_idealTensorSum` together with the
ideal `comulPreimageIdeal`, the counit compatibility of `f`, and the
automatic antipode compatibility `VasiuICM.bialgHom_comp_antipode`.

Geometrically this is the pullback along `Spec A → Spec B` of the closed
subgroup cut out by `I`; taking `I` to be the augmentation ideal produces the
kernel of a morphism of affine groups. -/
noncomputable def map {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : B →ₐc[k] A) (I : HopfIdeal k B) : HopfIdeal k A where
  toIdeal := Ideal.map (f : B →+* A) I.toIdeal
  comul_mem := by
    have h : Ideal.map (f : B →+* A) I.toIdeal ≤ comulPreimageIdeal k (Ideal.map (f : B →+* A) I.toIdeal) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      have hcm := LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := k) f) b
      simp only [LinearMap.comp_apply, LinearMap.coe_coe] at hcm
      simp only [Ideal.mem_comap, mem_comulPreimageIdeal]
      change Coalgebra.comul (R := k) (f b) ∈ _
      rw [← hcm]
      exact map_map_mem_idealTensorSum _
        (fun x hx => Ideal.mem_map_of_mem _ hx) (I.comul_mem b hb)
    exact fun a ha => h ha
  counit_zero := by
    have h : Ideal.map (f : B →+* A) I.toIdeal ≤ augmentationIdeal k A := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      have hc : Coalgebra.counit (R := k) (f b) = Coalgebra.counit (R := k) b :=
        LinearMap.congr_fun (CoalgHomClass.counit_comp (R := k) f) b
      simp only [Ideal.mem_comap, mem_augmentationIdeal]
      change Coalgebra.counit (R := k) (f b) = 0
      rw [hc]
      exact I.counit_zero b hb
    exact fun a ha => h ha
  antipode_mem := by
    have h : Ideal.map (f : B →+* A) I.toIdeal
        ≤ Ideal.comap (AffineGroupPoints.antipodeAlgHom k A) (Ideal.map (f : B →+* A) I.toIdeal) := by
      refine Ideal.map_le_iff_le_comap.mpr ?_
      intro b hb
      have hS : HopfAlgebra.antipode k (f b) = f (HopfAlgebra.antipode k b) := by
        simpa using! (LinearMap.congr_fun (bialgHom_comp_antipode (R := k) f) b).symm
      simp only [Ideal.mem_comap]
      change AffineGroupPoints.antipodeAlgHom k A (f b) ∈ _
      rw [AffineGroupPoints.antipodeAlgHom_apply, hS]
      exact Ideal.mem_map_of_mem (f : B →+* A) (I.antipode_mem b hb)
    exact fun a ha => h ha

@[simp]
theorem map_toIdeal {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : B →ₐc[k] A) (I : HopfIdeal k B) :
    (I.map f).toIdeal = Ideal.map (f : B →+* A) I.toIdeal := rfl

theorem mem_map_of_mem {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : B →ₐc[k] A) (I : HopfIdeal k B) {b : B} (hb : b ∈ I.toIdeal) :
    f b ∈ (I.map f).toIdeal :=
  Ideal.mem_map_of_mem _ hb

end Image

/-! ## The quotient Hopf algebra

Everything below is a transport of an axiom of `A` along the *surjection*
`mk : A →ₐ[k] A ⧸ I`.  Nothing is assumed. -/

variable (I : HopfIdeal k A)

/-- The quotient map `A → A ⧸ I` as an algebra homomorphism. -/
def mkAlgHom : A →ₐ[k] A ⧸ I.toIdeal := Ideal.Quotient.mkₐ k I.toIdeal

theorem mkAlgHom_surjective : Function.Surjective (I.mkAlgHom) :=
  Ideal.Quotient.mk_surjective

theorem mkAlgHom_apply (a : A) : I.mkAlgHom a = Ideal.Quotient.mk I.toIdeal a := rfl

theorem mkAlgHom_eq_zero {a : A} (ha : a ∈ I.toIdeal) : I.mkAlgHom a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr ha

/-- The `k`-linear map underlying the quotient map. -/
noncomputable abbrev mkLin : A →ₗ[k] A ⧸ I.toIdeal := I.mkAlgHom.toLinearMap

/-- **The descended comultiplication** `A ⧸ I →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I)`,
well defined exactly because of `HopfIdeal.comul_mem`. -/
noncomputable def comulQuot :
    (A ⧸ I.toIdeal) →ₐ[k] (A ⧸ I.toIdeal) ⊗[k] (A ⧸ I.toIdeal) :=
  Ideal.Quotient.liftₐ I.toIdeal
    ((Algebra.TensorProduct.map I.mkAlgHom I.mkAlgHom).comp (Bialgebra.comulAlgHom k A))
    (by
      intro a ha
      have h : TensorProduct.map I.mkLin I.mkLin (Coalgebra.comul (R := k) a) = 0 :=
        map_map_eq_zero_of_mem_idealTensorSum I.mkAlgHom
          (fun b hb => I.mkAlgHom_eq_zero hb) (I.comul_mem a ha)
      simpa using! h)

@[simp]
theorem comulQuot_mk (a : A) :
    I.comulQuot (I.mkAlgHom a) = TensorProduct.map I.mkLin I.mkLin (Coalgebra.comul (R := k) a) :=
  rfl

@[simp]
theorem comulQuot_toLinearMap_mk (a : A) :
    I.comulQuot.toLinearMap (I.mkAlgHom a)
      = TensorProduct.map I.mkLin I.mkLin (Coalgebra.comul (R := k) a) := rfl

/-- **The descended counit** `A ⧸ I →ₐ[k] k`, well defined by
`HopfIdeal.counit_zero`. -/
noncomputable def counitQuot : (A ⧸ I.toIdeal) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I.toIdeal (Bialgebra.counitAlgHom k A) I.counit_zero

@[simp]
theorem counitQuot_mk (a : A) : I.counitQuot (I.mkAlgHom a) = Coalgebra.counit (R := k) a := rfl

@[simp]
theorem counitQuot_toLinearMap_mk (a : A) :
    I.counitQuot.toLinearMap (I.mkAlgHom a) = Coalgebra.counit (R := k) a := rfl

/-- **The descended antipode** `A ⧸ I →ₐ[k] A ⧸ I`, well defined by
`HopfIdeal.antipode_mem`.  It is an algebra map because the antipode of a
commutative Hopf algebra is one (`AffineGroupPoints.antipodeAlgHom`). -/
noncomputable def antipodeQuot : (A ⧸ I.toIdeal) →ₐ[k] (A ⧸ I.toIdeal) :=
  Ideal.Quotient.liftₐ I.toIdeal
    (I.mkAlgHom.comp (AffineGroupPoints.antipodeAlgHom k A))
    (fun a ha => I.mkAlgHom_eq_zero (I.antipode_mem a ha))

@[simp]
theorem antipodeQuot_mk (a : A) :
    I.antipodeQuot (I.mkAlgHom a) = I.mkAlgHom (HopfAlgebra.antipode k a) := rfl

@[simp]
theorem antipodeQuot_toLinearMap_mk (a : A) :
    I.antipodeQuot.toLinearMap (I.mkAlgHom a) = I.mkAlgHom (HopfAlgebra.antipode k a) := rfl

/-! ### Naturality lemmas used to transport the axioms

Each one says that the descended structure map, applied after the quotient
surjection, is the image of the corresponding structure map of `A`.  Together
they turn every Hopf axiom of `A ⧸ I` into the corresponding axiom of `A`. -/

theorem rTensor_comulQuot (t : A ⊗[k] A) :
    LinearMap.rTensor (A ⧸ I.toIdeal) I.comulQuot.toLinearMap
        (TensorProduct.map I.mkLin I.mkLin t)
      = TensorProduct.map (TensorProduct.map I.mkLin I.mkLin) I.mkLin
          (LinearMap.rTensor A (Coalgebra.comul (R := k) (A := A)) t) := by
  rw [LinearMap.rTensor, LinearMap.rTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add p q hp hq => simp [hp, hq]

theorem lTensor_comulQuot (t : A ⊗[k] A) :
    LinearMap.lTensor (A ⧸ I.toIdeal) I.comulQuot.toLinearMap
        (TensorProduct.map I.mkLin I.mkLin t)
      = TensorProduct.map I.mkLin (TensorProduct.map I.mkLin I.mkLin)
          (LinearMap.lTensor A (Coalgebra.comul (R := k) (A := A)) t) := by
  rw [LinearMap.lTensor, LinearMap.lTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add p q hp hq => simp [hp, hq]

theorem rTensor_counitQuot (t : A ⊗[k] A) :
    LinearMap.rTensor (A ⧸ I.toIdeal) I.counitQuot.toLinearMap
        (TensorProduct.map I.mkLin I.mkLin t)
      = TensorProduct.map (LinearMap.id (R := k) (M := k)) I.mkLin
          (LinearMap.rTensor A (Coalgebra.counit (R := k) (A := A)) t) := by
  rw [LinearMap.rTensor, LinearMap.rTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add p q hp hq => simp [hp, hq]

theorem lTensor_counitQuot (t : A ⊗[k] A) :
    LinearMap.lTensor (A ⧸ I.toIdeal) I.counitQuot.toLinearMap
        (TensorProduct.map I.mkLin I.mkLin t)
      = TensorProduct.map I.mkLin (LinearMap.id (R := k) (M := k))
          (LinearMap.lTensor A (Coalgebra.counit (R := k) (A := A)) t) := by
  rw [LinearMap.lTensor, LinearMap.lTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add p q hp hq => simp [hp, hq]

theorem mul_rTensor_antipodeQuot (t : A ⊗[k] A) :
    LinearMap.mul' k (A ⧸ I.toIdeal)
        (LinearMap.rTensor (A ⧸ I.toIdeal) I.antipodeQuot.toLinearMap
          (TensorProduct.map I.mkLin I.mkLin t))
      = I.mkAlgHom (LinearMap.mul' k A
          (LinearMap.rTensor A (HopfAlgebra.antipode k (A := A)) t)) := by
  rw [LinearMap.rTensor, LinearMap.rTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipodeQuot_mk]
  | add p q hp hq => simp [hp, hq]

theorem mul_lTensor_antipodeQuot (t : A ⊗[k] A) :
    LinearMap.mul' k (A ⧸ I.toIdeal)
        (LinearMap.lTensor (A ⧸ I.toIdeal) I.antipodeQuot.toLinearMap
          (TensorProduct.map I.mkLin I.mkLin t))
      = I.mkAlgHom (LinearMap.mul' k A
          (LinearMap.lTensor A (HopfAlgebra.antipode k (A := A)) t)) := by
  rw [LinearMap.lTensor, LinearMap.lTensor]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipodeQuot_mk]
  | add p q hp hq => simp [hp, hq]

theorem assoc_comp_map_map :
    (TensorProduct.assoc k (A ⧸ I.toIdeal) (A ⧸ I.toIdeal) (A ⧸ I.toIdeal) :
        _ →ₗ[k] _) ∘ₗ TensorProduct.map (TensorProduct.map I.mkLin I.mkLin) I.mkLin
      = TensorProduct.map I.mkLin (TensorProduct.map I.mkLin I.mkLin) ∘ₗ
          (TensorProduct.assoc k A A A : _ →ₗ[k] _) := by
  ext a b c
  simp

theorem assoc_map_map (u : (A ⊗[k] A) ⊗[k] A) :
    (TensorProduct.assoc k (A ⧸ I.toIdeal) (A ⧸ I.toIdeal) (A ⧸ I.toIdeal)).toLinearMap
        (TensorProduct.map (TensorProduct.map I.mkLin I.mkLin) I.mkLin u)
      = TensorProduct.map I.mkLin (TensorProduct.map I.mkLin I.mkLin)
          (TensorProduct.assoc k A A A u) :=
  LinearMap.congr_fun I.assoc_comp_map_map u

/-! ### The quotient is a coalgebra, a bialgebra and a Hopf algebra -/

/-- **The quotient of a Hopf algebra by a Hopf ideal is a coalgebra**, with the
descended comultiplication and counit.  Each axiom is checked after the
surjection `A → A ⧸ I`, where it becomes the corresponding axiom of `A`. -/
noncomputable def quotientCoalgebra : Coalgebra k (A ⧸ I.toIdeal) where
  comul := I.comulQuot.toLinearMap
  counit := I.counitQuot.toLinearMap
  coassoc := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := I.mkAlgHom_surjective x
    simp only [LinearMap.comp_apply, comulQuot_toLinearMap_mk]
    rw [rTensor_comulQuot, assoc_map_map, lTensor_comulQuot, Coalgebra.coassoc_apply]
  rTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := I.mkAlgHom_surjective x
    simp only [LinearMap.comp_apply, comulQuot_toLinearMap_mk]
    rw [rTensor_counitQuot, Coalgebra.rTensor_counit_comul]
    simp
  lTensor_counit_comp_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, rfl⟩ := I.mkAlgHom_surjective x
    simp only [LinearMap.comp_apply, comulQuot_toLinearMap_mk]
    rw [lTensor_counitQuot, Coalgebra.lTensor_counit_comul]
    simp

/-- **The quotient of a Hopf algebra by a Hopf ideal is a bialgebra**: the
descended comultiplication and counit are algebra maps by construction. -/
noncomputable def quotientBialgebra : Bialgebra k (A ⧸ I.toIdeal) :=
  letI := I.quotientCoalgebra
  Bialgebra.mk' k (A ⧸ I.toIdeal)
    (by exact map_one I.counitQuot) (fun {a b} => by exact map_mul I.counitQuot a b)
    (by exact map_one I.comulQuot) (fun {a b} => by exact map_mul I.comulQuot a b)

/-- First antipode axiom for the descended structure maps: the transport of
`HopfAlgebra.mul_antipode_rTensor_comul` along the quotient surjection. -/
theorem mul_antipodeQuot_rTensor_comulQuot :
    LinearMap.mul' k (A ⧸ I.toIdeal) ∘ₗ
        LinearMap.rTensor (A ⧸ I.toIdeal) I.antipodeQuot.toLinearMap ∘ₗ I.comulQuot.toLinearMap
      = Algebra.linearMap k (A ⧸ I.toIdeal) ∘ₗ I.counitQuot.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := I.mkAlgHom_surjective x
  simp only [LinearMap.comp_apply, comulQuot_toLinearMap_mk, counitQuot_toLinearMap_mk]
  rw [mul_rTensor_antipodeQuot, HopfAlgebra.mul_antipode_rTensor_comul_apply]
  simp

/-- Second antipode axiom for the descended structure maps. -/
theorem mul_antipodeQuot_lTensor_comulQuot :
    LinearMap.mul' k (A ⧸ I.toIdeal) ∘ₗ
        LinearMap.lTensor (A ⧸ I.toIdeal) I.antipodeQuot.toLinearMap ∘ₗ I.comulQuot.toLinearMap
      = Algebra.linearMap k (A ⧸ I.toIdeal) ∘ₗ I.counitQuot.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := I.mkAlgHom_surjective x
  simp only [LinearMap.comp_apply, comulQuot_toLinearMap_mk, counitQuot_toLinearMap_mk]
  rw [mul_lTensor_antipodeQuot, HopfAlgebra.mul_antipode_lTensor_comul_apply]
  simp

/-- **The quotient of a Hopf algebra by a Hopf ideal is a Hopf algebra.**

The antipode is the descended one, and the two antipode axioms are transported
along the quotient surjection from the antipode axioms of `A`.  Being a Hopf
algebra is therefore a theorem about the quotient, not a field of
`HopfIdeal`. -/
noncomputable def quotientHopfAlgebra : HopfAlgebra k (A ⧸ I.toIdeal) :=
  letI := I.quotientBialgebra
  { antipode := I.antipodeQuot.toLinearMap
    mul_antipode_rTensor_comul := I.mul_antipodeQuot_rTensor_comulQuot
    mul_antipode_lTensor_comul := I.mul_antipodeQuot_lTensor_comulQuot }

noncomputable instance instHopfAlgebraQuotient : HopfAlgebra k (A ⧸ I.toIdeal) :=
  I.quotientHopfAlgebra

/-- The coalgebra structure of the quotient, stated for the quotient's own `k`-module structure
(Mathlib v4.37: the bialgebra's module structure is no longer found at instance transparency). -/
noncomputable instance instCoalgebraQuotient : Coalgebra k (A ⧸ I.toIdeal) :=
  I.quotientBialgebra.toCoalgebra

@[simp]
theorem comul_mk (a : A) :
    Coalgebra.comul (R := k) (I.mkAlgHom a)
      = TensorProduct.map I.mkLin I.mkLin (Coalgebra.comul (R := k) a) := rfl

@[simp]
theorem counit_mk (a : A) :
    Coalgebra.counit (R := k) (I.mkAlgHom a) = Coalgebra.counit (R := k) a := rfl

@[simp]
theorem antipode_mk (a : A) :
    HopfAlgebra.antipode k (I.mkAlgHom a) = I.mkAlgHom (HopfAlgebra.antipode k a) := rfl

/-! ### The quotient morphism -/

/-- **The quotient map as a bialgebra homomorphism** `A →ₐc[k] A ⧸ I`, i.e.
contravariantly the inclusion of the closed subgroup `Spec (A/I)` into
`Spec A`. -/
noncomputable def mkBialgHom : A →ₐc[k] (A ⧸ I.toIdeal) :=
  BialgHom.ofAlgHom I.mkAlgHom (by ext a; rfl) (by ext a; rfl)

@[simp]
theorem mkBialgHom_apply (a : A) : I.mkBialgHom a = I.mkAlgHom a := rfl

theorem mkBialgHom_surjective : Function.Surjective (I.mkBialgHom) :=
  I.mkAlgHom_surjective

/-! ### The first isomorphism theorem for surjective bialgebra maps -/

/-- **A surjective bialgebra map factors through the quotient by its Hopf
kernel.**  This is the coordinate-algebra form of the closed subgroup cut out
by the kernel Hopf ideal. -/
noncomputable def quotientKerBialgHom {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f) :
    (A ⧸ (kerOfSurjective f hf).toIdeal) →ₐc[k] B := by
  let K := kerOfSurjective f hf
  let g : (A ⧸ K.toIdeal) →ₐ[k] B :=
    Ideal.Quotient.liftₐ K.toIdeal (f : A →ₐ[k] B) (by
      intro a ha
      change f a = 0
      simpa [K, kerOfSurjective_toIdeal] using! ha)
  refine BialgHom.ofAlgHom g ?hcounit ?hcomul
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change Coalgebra.counit (R := k) (g (K.mkAlgHom a)) =
      Coalgebra.counit (R := k) (K.mkAlgHom a)
    have hfg : g (K.mkAlgHom a) = f a := by rfl
    rw [hfg, counit_mk]
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp (R := k) f) a
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change TensorProduct.map (g : (A ⧸ K.toIdeal) →ₗ[k] B)
        (g : (A ⧸ K.toIdeal) →ₗ[k] B)
        (Coalgebra.comul (R := k) (K.mkAlgHom a)) =
      Coalgebra.comul (R := k) (g (K.mkAlgHom a))
    have hfg : g (K.mkAlgHom a) = f a := by rfl
    have hlin : (g : (A ⧸ K.toIdeal) →ₗ[k] B).comp K.mkLin =
        f.toCoalgHom.toLinearMap := by
      ext z
      rfl
    rw [comul_mk, hfg, TensorProduct.map_map, hlin]
    exact LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := k) f) a

@[simp]
theorem quotientKerBialgHom_mk {B : Type w} [CommRing B] [HopfAlgebra k B]
    (f : A →ₐc[k] B) (hf : Function.Surjective f) (a : A) :
    quotientKerBialgHom f hf ((kerOfSurjective f hf).mkAlgHom a) = f a := rfl

/-- **First isomorphism theorem for surjective bialgebra maps.**  The target of
a surjective bialgebra morphism is bialgebra-isomorphic to the Hopf quotient by
its kernel. -/
noncomputable def quotientKerOfSurjectiveBialgEquiv {B : Type w} [CommRing B]
    [HopfAlgebra k B] (f : A →ₐc[k] B) (hf : Function.Surjective f) :
    (A ⧸ (kerOfSurjective f hf).toIdeal) ≃ₐc[k] B := by
  let K := kerOfSurjective f hf
  let g := quotientKerBialgHom f hf
  refine BialgEquiv.ofBijective g ?bij
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    obtain ⟨b, rfl⟩ := K.mkAlgHom_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [kerOfSurjective_toIdeal]
    change (f : A →ₐ[k] B) (a - b) = 0
    have hag : g (K.mkAlgHom a) = f a := by rfl
    have hbg : g (K.mkAlgHom b) = f b := by rfl
    have h2 : f a = f b := hag.symm.trans (hxy.trans hbg)
    simpa [map_sub, sub_eq_zero] using! h2
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨K.mkAlgHom a, by rfl⟩

/-! ### Finite type and the quotient affine group -/

/-- The quotient of a finite-type algebra by a Hopf ideal is of finite type. -/
theorem quotient_finiteType [Algebra.FiniteType k A] :
    Algebra.FiniteType k (A ⧸ I.toIdeal) :=
  Algebra.FiniteType.of_surjective I.mkAlgHom I.mkAlgHom_surjective

/-! ### Comparing quotients by equal Hopf ideals

The two constructions below produce **bialgebra** equivalences (`≃ₐc[k]`), not
merely algebra equivalences.  Since both sides are coordinate algebras of
affine groups, only a bialgebra equivalence identifies the affine groups; an
`AlgEquiv` identifies the underlying affine schemes and forgets the group
law. -/

/-- **Equal Hopf ideals have canonically isomorphic quotient Hopf algebras.**
The closed subgroups cut out by two equal Hopf ideals are the *same* affine
group, so the comparison is a bialgebra equivalence. -/
noncomputable def quotientCongrBialg {I J : HopfIdeal k A} (h : I = J) :
    (A ⧸ I.toIdeal) ≃ₐc[k] (A ⧸ J.toIdeal) :=
  h ▸ BialgEquiv.refl k (A ⧸ I.toIdeal)

/-- **The quotient by the zero Hopf ideal is the Hopf algebra itself**, as a
bialgebra equivalence: the closed subgroup cut out by `⊥` is the whole affine
group. -/
noncomputable def botQuotientBialgEquiv :
    (A ⧸ (⊥ : HopfIdeal k A).toIdeal) ≃ₐc[k] A :=
  (BialgEquiv.ofBijective (⊥ : HopfIdeal k A).mkBialgHom
    ⟨by
      intro a b hab
      have h : (⊥ : HopfIdeal k A).mkAlgHom (a - b) = 0 := by
        first
          | (rw [map_sub, sub_eq_zero]; exact hab)
          | simpa [map_sub, sub_eq_zero] using! congrArg (fun x => x - (⊥ : HopfIdeal k A).mkAlgHom b) hab
      have := Ideal.Quotient.eq_zero_iff_mem.mp h
      rw [bot_toIdeal, Ideal.mem_bot, sub_eq_zero] at this
      exact this,
      (⊥ : HopfIdeal k A).mkBialgHom_surjective⟩).symm

end HopfIdeal

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- A Hopf ideal of the coordinate algebra of an affine group. -/
abbrev HopfIdealOf (G : AffineGroupHopf.{u, v} k) : Type v := HopfIdeal k G.Coord

/-- **The affine group cut out by a Hopf ideal**: its coordinate algebra is the
quotient Hopf algebra, and finite type is free because a quotient of a
finite-type algebra is of finite type.  Unlike the AE.3 equalizer, this
construction acquires no side condition. -/
noncomputable def quotientAffineGroup {G : AffineGroupHopf.{u, v} k} (I : G.HopfIdealOf) :
    AffineGroupHopf.{u, v} k where
  Coord := G.Coord ⧸ I.toIdeal
  finiteTypeCoord := I.quotient_finiteType

@[simp]
theorem quotientAffineGroup_Coord {G : AffineGroupHopf.{u, v} k} (I : G.HopfIdealOf) :
    (quotientAffineGroup I).Coord = (G.Coord ⧸ I.toIdeal) := rfl

/-- **The inclusion of the closed subgroup cut out by a Hopf ideal**, as a
morphism of affine groups `Spec(A/I) → Spec A`; contravariantly it is the
quotient bialgebra map. -/
noncomputable def quotientInclusion {G : AffineGroupHopf.{u, v} k} (I : G.HopfIdealOf) :
    AffineGroupHopf.Hom (quotientAffineGroup I) G :=
  I.mkBialgHom

@[simp]
theorem quotientInclusion_apply {G : AffineGroupHopf.{u, v} k} (I : G.HopfIdealOf) (a : G.Coord) :
    quotientInclusion I a = I.mkAlgHom a := rfl

end AffineGroupHopf

/-! ## Anti-vacuity: the augmentation quotient is the identity subgroup -/

namespace HopfIdeal

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- Modulo the augmentation ideal every element is congruent to its counit: the
quotient by `ker ε` is the identity section. -/
theorem mk_augmentation_eq (a : A) :
    (augmentation k A).mkAlgHom a
      = algebraMap k (A ⧸ (augmentation k A).toIdeal) (Coalgebra.counit (R := k) a) := by
  have h : a - algebraMap k A (Coalgebra.counit (R := k) a) ∈ (augmentation k A).toIdeal := by
    show Coalgebra.counit (R := k) (a - algebraMap k A (Coalgebra.counit (R := k) a)) = 0
    simp
  have := (augmentation k A).mkAlgHom_eq_zero h
  rw [map_sub, AlgHom.commutes] at this
  linear_combination (norm := ring_nf) this

end HopfIdeal

namespace AffineGroupHopf

variable {k : Type u} [CommRing k]

/-- **Every point of the augmentation quotient is the identity.**

For any affine group `G` and any commutative `k`-algebra `B`, the map on
`B`-points induced by the inclusion of the closed subgroup cut out by the
augmentation ideal sends every point to `1 ∈ G(B)`.  So the closed subgroup
`Spec(O(G)/ker ε)` really is the identity subgroup, and the quotient
construction is tested on a Hopf ideal other than `⊥`. -/
theorem pointsMap_quotientInclusion_augmentation_eq_one (G : AffineGroupHopf.{u, v} k)
    {B : Type w} [CommRing B] [Algebra k B]
    (f : (quotientAffineGroup (HopfIdeal.augmentation k G.Coord)).Points B) :
    AffineGroupHopf.Hom.pointsMap (A := B)
        (quotientInclusion (HopfIdeal.augmentation k G.Coord)) f = 1 := by
  refine Points.ext fun a => ?_
  show f ((HopfIdeal.augmentation k G.Coord).mkAlgHom a)
    = algebraMap k B (Coalgebra.counit (R := k) a)
  rw [HopfIdeal.mk_augmentation_eq]
  exact (Points.toAlgHom f).commutes _

/-- The augmentation ideal of `𝔾ₘ` is **not** the zero ideal: `T - 1` is a
nonzero element of it.  So the anti-vacuity statement above is not a statement
about the trivial Hopf ideal in disguise. -/
theorem augmentationIdeal_multiplicativeGroup_ne_bot (k : Type u) [CommRing k] [Nontrivial k] :
    HopfIdeal.augmentationIdeal k (multiplicativeGroup k).Coord ≠ ⊥ := by
  intro h
  have hmem : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial k)
      ∈ HopfIdeal.augmentationIdeal k (multiplicativeGroup k).Coord := by
    show Coalgebra.counit (R := k) (LaurentPolynomial.T 1 - 1 : LaurentPolynomial k) = 0
    rw [map_sub]
    erw [LaurentPolynomial.counit_T]
    simp
  have hmem' : (LaurentPolynomial.T 1 - 1 : (multiplicativeGroup k).Coord) ∈
      (⊥ : Ideal (multiplicativeGroup k).Coord) := h ▸ hmem
  rw [Ideal.mem_bot] at hmem'
  exact multiplicativeGroup_coord_nontrivial k (sub_eq_zero.mp hmem')

end AffineGroupHopf

end VasiuICM

#print axioms VasiuICM.HopfIdeal.mk_augmentation_eq
#print axioms VasiuICM.AffineGroupHopf.pointsMap_quotientInclusion_augmentation_eq_one
