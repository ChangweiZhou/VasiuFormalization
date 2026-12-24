import Mathlib

/-!
# Effective flat descent for modules and for algebras

This file proves, with no external hypotheses, the algebraic heart of *effective*
faithfully flat descent — the statement that a descent datum is effective, i.e.
that the descended object actually exists.  The pinned Mathlib contains only the
*comonadicity* of extension of scalars along a faithfully flat ring map
(`comonadicExtendScalars`, in `Mathlib/Algebra/Category/ModuleCat/Descent.lean`),
whose own module docstring records effectivity of descent as a `TODO`; and, at
the level of ring homomorphisms, only descent of *properties*
(`RingHom.FaithfullyFlat.codescendsAlong_bijective` and friends).  Neither
produces the descended module.

## The formulation

Let `R → S` be a ring map and `N` an `S`-module.  A *descent datum* on `N`
(equivalently, a coalgebra structure for the comonad `S ⊗[R] -` induced by the
extension/restriction adjunction) is an `S`-linear map

```text
γ : N →ₗ[S] S ⊗[R] N
```

— where `S ⊗[R] N` carries the `S`-action on the *left* tensor factor —
satisfying the counit law `ε ∘ γ = id` (with `ε (s ⊗ₜ n) = s • n`) and the
coassociativity law `(id_S ⊗ γ) ∘ γ = (id_S ⊗ η) ∘ γ` (with `η n = 1 ⊗ₜ n`).
The cofree datum on an `R`-module `M` is `S ⊗[R] M` with
`γ (s ⊗ₜ m) = s ⊗ₜ (1 ⊗ₜ m)`; the theorem below says that, `S` being `R`-flat,
*every* datum is of that shape.

## Main results

* `VasiuICM.FlatDescent.DescentDatum.desc` — the descended `R`-module, defined
  concretely as the equalizer `{n : N | γ n = 1 ⊗ₜ n}`.
* `VasiuICM.FlatDescent.DescentDatum.equiv` — **effective descent for modules**:
  the canonical `S`-linear map `S ⊗[R] desc → N`, `s ⊗ₜ m ↦ s • m`, is an
  isomorphism.  Only flatness of `S` over `R` is used (faithful flatness is what
  makes the descent *functor* fully faithful, which is a separate statement; it
  is not needed for effectivity).
* `VasiuICM.FlatDescent.AlgebraDescentDatum.descAlg` and
  `VasiuICM.FlatDescent.AlgebraDescentDatum.algEquiv` — **effective descent for
  commutative algebras**: if the datum is moreover a ring homomorphism, the
  equalizer is an `R`-subalgebra and `S ⊗[R] descAlg ≃ₐ[S] C`.

Geometrically `algEquiv` is exactly the effectivity of an fpqc descent datum for
*affine* schemes over an affine base (Stacks 0244/023M): the affine `S`-scheme
`Spec C` with its descent datum descends to the affine `R`-scheme
`Spec descAlg`, and the base change of the latter along `Spec S → Spec R` is
`Spec C`.

Nothing in this file is specific to the Vasiu–Moonen sources; it is general
commutative algebra.  It complements
`RequestProject/Verified/FaithfullyFlatAmitsur.lean`, which proves the
*equalizer* half of faithfully flat descent (descent of morphisms).
-/

open TensorProduct

namespace VasiuICM.FlatDescent

/-! ## 1. The comonad `S ⊗[R] -` on `S`-modules -/

section Module

variable {R S N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The counit `ε : S ⊗[R] N → N`, `s ⊗ₜ n ↦ s • n`, of the extension /
restriction of scalars adjunction, as an `S`-linear map. -/
noncomputable def counit : S ⊗[R] N →ₗ[S] N :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s => s • (LinearMap.id : N →ₗ[R] N)
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [mul_smul] }

@[simp] lemma counit_tmul (s : S) (n : N) : counit (R := R) (s ⊗ₜ[R] n) = s • n := rfl

/-- The unit `η : N → S ⊗[R] N`, `n ↦ 1 ⊗ₜ n`, of the extension / restriction of
scalars adjunction, as an `R`-linear map. -/
noncomputable def eta : N →ₗ[R] S ⊗[R] N := TensorProduct.mk R S N 1

omit [Module S N] [IsScalarTower R S N] in
@[simp] lemma eta_apply (n : N) : eta (S := S) n = (1 : S) ⊗ₜ[R] n := rfl

variable (R S N) in
/-- **A descent datum on an `S`-module `N` relative to `R`.**

This is a coalgebra structure for the comonad `S ⊗[R] -` on `S`-modules: an
`S`-linear `γ : N → S ⊗[R] N` satisfying the counit and coassociativity laws.
It is the module-theoretic form of an fpqc descent datum on a quasi-coherent
sheaf along `Spec S → Spec R`. -/
structure DescentDatum where
  /-- The coaction `γ : N → S ⊗[R] N`. -/
  gamma : N →ₗ[S] S ⊗[R] N
  /-- The counit law `ε ∘ γ = id`. -/
  counit_gamma : ∀ n, counit (R := R) (gamma n) = n
  /-- The coassociativity (cocycle) law `(id_S ⊗ γ) ∘ γ = (id_S ⊗ η) ∘ γ`. -/
  coassoc : ∀ n, LinearMap.lTensor S (gamma.restrictScalars R) (gamma n)
      = LinearMap.lTensor S (eta (S := S)) (gamma n)

namespace DescentDatum

variable (D : DescentDatum R S N)

/-- **The descended `R`-module**, the equalizer `{n : N | γ n = 1 ⊗ₜ n}`. -/
noncomputable def desc : Submodule R N := LinearMap.ker (D.gamma.restrictScalars R - eta)

lemma mem_desc {n : N} : n ∈ D.desc ↔ D.gamma n = (1 : S) ⊗ₜ[R] n := by
  simp [desc, LinearMap.sub_apply, sub_eq_zero]

/-- The `S`-linear inclusion `S ⊗[R] desc → S ⊗[R] N`. -/
noncomputable def incl : S ⊗[R] D.desc →ₗ[S] S ⊗[R] N :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id D.desc.subtype

lemma incl_eq : ⇑D.incl = ⇑(LinearMap.lTensor S D.desc.subtype) := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [incl]
  | add a b ha hb => simp [ha, hb]

@[simp] lemma incl_tmul (s : S) (m : D.desc) : D.incl (s ⊗ₜ[R] m) = s ⊗ₜ[R] (m : N) := rfl

/-- The canonical comparison map `S ⊗[R] desc → N`, `s ⊗ₜ m ↦ s • m`. -/
noncomputable def compare : S ⊗[R] D.desc →ₗ[S] N := counit ∘ₗ D.incl

@[simp] lemma compare_tmul (s : S) (m : D.desc) : D.compare (s ⊗ₜ[R] m) = s • (m : N) := rfl

variable [Module.Flat R S]

lemma incl_injective : Function.Injective D.incl := by
  rw [incl_eq]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

/-- Coassociativity says exactly that `γ n` lies in `S ⊗[R] desc ⊆ S ⊗[R] N`;
flatness of `S` is what identifies the latter submodule with the base change of
the equalizer. -/
lemma gamma_mem_range (n : N) : D.gamma n ∈ LinearMap.range D.incl := by
  have hex : Function.Exact ⇑(LinearMap.lTensor S D.desc.subtype)
      ⇑(LinearMap.lTensor S (D.gamma.restrictScalars R - eta)) :=
    Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map _)
  have h0 : LinearMap.lTensor S (D.gamma.restrictScalars R - eta) (D.gamma n) = 0 := by
    have h := D.coassoc n
    rw [LinearMap.lTensor_sub]
    simp [LinearMap.sub_apply, h]
  obtain ⟨x, hx⟩ := (hex _).mp h0
  exact ⟨x, by rw [show ⇑D.incl = _ from D.incl_eq]; exact hx⟩

/-- The coaction, corestricted to `S ⊗[R] desc`; this is the inverse of the
comparison map. -/
noncomputable def gammaTilde : N →ₗ[S] S ⊗[R] D.desc :=
  (LinearEquiv.ofInjective D.incl D.incl_injective).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range D.incl) D.gamma D.gamma_mem_range

lemma incl_gammaTilde (n : N) : D.incl (D.gammaTilde n) = D.gamma n := by
  simp only [gammaTilde, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective D.incl D.incl_injective).right_inv ⟨D.gamma n, D.gamma_mem_range n⟩)

lemma compare_gammaTilde (n : N) : D.compare (D.gammaTilde n) = n := by
  rw [compare, LinearMap.comp_apply, incl_gammaTilde, D.counit_gamma]

lemma gammaTilde_compare (x : S ⊗[R] D.desc) : D.gammaTilde (D.compare x) = x := by
  apply D.incl_injective
  rw [incl_gammaTilde]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m =>
      have hm : D.gamma (m : N) = (1 : S) ⊗ₜ[R] (m : N) := (mem_desc D).mp m.2
      simp [hm, TensorProduct.smul_tmul']
  | add a b ha hb => simp [ha, hb]

/-- **Effective flat descent for modules.**

For a flat ring map `R → S` and a descent datum `γ` on an `S`-module `N`, the
canonical map `S ⊗[R] desc → N`, `s ⊗ₜ m ↦ s • m`, from the base change of the
equalizer `desc = {n | γ n = 1 ⊗ₜ n}` is an isomorphism of `S`-modules.

Equivalently: every descent datum along `Spec S → Spec R` is effective. -/
noncomputable def equiv : S ⊗[R] D.desc ≃ₗ[S] N :=
  LinearEquiv.ofLinear D.compare D.gammaTilde
    (LinearMap.ext D.compare_gammaTilde) (LinearMap.ext D.gammaTilde_compare)

@[simp] lemma equiv_tmul (s : S) (m : D.desc) : D.equiv (s ⊗ₜ[R] m) = s • (m : N) := rfl

/-- The comparison map is bijective — the plain-function form of `equiv`. -/
theorem bijective_compare : Function.Bijective D.compare := D.equiv.bijective

end DescentDatum

/-! ### Non-vacuity: the cofree datum -/

variable (S) in
/-- **The cofree descent datum** on the base change `S ⊗[R] M` of an `R`-module
`M`, with coaction `s ⊗ₜ m ↦ s ⊗ₜ (1 ⊗ₜ m)`.  This is the datum the descent
functor `M ↦ S ⊗[R] M` produces, and it witnesses that `DescentDatum` is not a
vacuous notion; `DescentDatum.equiv` says every datum is of this shape. -/
noncomputable def cofree (M : Type*) [AddCommGroup M] [Module R M] :
    DescentDatum R S (S ⊗[R] M) where
  gamma := TensorProduct.AlgebraTensorModule.map LinearMap.id (TensorProduct.mk R S M 1)
  counit_gamma x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp [ha, hb]
  coassoc x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp
    | add a b ha hb => simp [ha, hb]

end Module

/-! ## 2. Effective flat descent for commutative algebras -/

section Algebra

variable {R S C : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing C]
  [Algebra R C] [Algebra S C] [IsScalarTower R S C]

variable (R S C) in
/-- **A descent datum on a commutative `S`-algebra `C` relative to `R`.**

The same data as `DescentDatum`, with the coaction required to be a homomorphism
of `S`-algebras into `S ⊗[R] C`.  Geometrically this is an fpqc descent datum on
the affine `S`-scheme `Spec C` along `Spec S → Spec R`. -/
structure AlgebraDescentDatum where
  /-- The coaction `γ : C → S ⊗[R] C`, an `S`-algebra homomorphism. -/
  gamma : C →ₐ[S] S ⊗[R] C
  /-- The counit law. -/
  counit_gamma : ∀ c, counit (R := R) (gamma c) = c
  /-- The coassociativity (cocycle) law. -/
  coassoc : ∀ c, LinearMap.lTensor S ((gamma.toLinearMap).restrictScalars R) (gamma c)
      = LinearMap.lTensor S (eta (S := S)) (gamma c)

/-- Auxiliary: an `S`-linear isomorphism `S ⊗[R] P ≃ C` from an `R`-subalgebra `P`
which is `s ⊗ₜ m ↦ s • m` on pure tensors is an isomorphism of `S`-algebras. -/
noncomputable def algEquivAux (P : Subalgebra R C) (e : S ⊗[R] ↥P ≃ₗ[S] C)
    (he : ∀ (s : S) (m : P), e (s ⊗ₜ[R] m) = s • (m : C)) : S ⊗[R] ↥P ≃ₐ[S] C := by
  -- Mathlib Dec 2026: `ofLinearEquiv` no longer asks for the unit, only for products.
  refine AlgEquiv.ofLinearEquiv e ?_
  intro x y
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | tmul s m =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | tmul t n =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, he, he, he]
          push_cast
          simp [Algebra.smul_def, mul_comm, mul_assoc, mul_left_comm]
      | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]

omit [IsScalarTower R S C] in
@[simp] lemma algEquivAux_apply (P : Subalgebra R C) (e : S ⊗[R] ↥P ≃ₗ[S] C)
    (he : ∀ (s : S) (m : P), e (s ⊗ₜ[R] m) = s • (m : C)) (x : S ⊗[R] ↥P) :
    algEquivAux P e he x = e x := rfl

namespace AlgebraDescentDatum

variable (D : AlgebraDescentDatum R S C)

/-- The underlying module-level descent datum. -/
def toDescentDatum : DescentDatum R S C where
  gamma := D.gamma.toLinearMap
  counit_gamma := D.counit_gamma
  coassoc := D.coassoc

lemma mem_desc {c : C} : c ∈ D.toDescentDatum.desc ↔ D.gamma c = (1 : S) ⊗ₜ[R] c :=
  DescentDatum.mem_desc _

lemma one_mem_desc : (1 : C) ∈ D.toDescentDatum.desc := by
  rw [D.mem_desc, map_one, Algebra.TensorProduct.one_def]

lemma mul_mem_desc {x y : C} (hx : x ∈ D.toDescentDatum.desc)
    (hy : y ∈ D.toDescentDatum.desc) : x * y ∈ D.toDescentDatum.desc := by
  rw [D.mem_desc] at hx hy ⊢
  rw [map_mul, hx, hy, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **The descended `R`-algebra**: the equalizer `{c : C | γ c = 1 ⊗ₜ c}`, which
is an `R`-subalgebra of `C` because `γ` is a ring homomorphism. -/
noncomputable def descAlg : Subalgebra R C :=
  D.toDescentDatum.desc.toSubalgebra D.one_mem_desc
    (fun _ _ hx hy => D.mul_mem_desc hx hy)

@[simp] lemma mem_descAlg {c : C} : c ∈ D.descAlg ↔ D.gamma c = (1 : S) ⊗ₜ[R] c :=
  D.mem_desc

/-- **Effective flat descent for commutative algebras.**

For a flat ring map `R → S` and a descent datum on a commutative `S`-algebra
`C`, the canonical map `S ⊗[R] descAlg → C`, `s ⊗ₜ c ↦ s • c`, is an isomorphism
of `S`-algebras.

Geometrically: an fpqc descent datum on an affine scheme over an affine base is
effective, and the descended affine scheme is `Spec descAlg`. -/
noncomputable def algEquiv [Module.Flat R S] : S ⊗[R] D.descAlg ≃ₐ[S] C :=
  algEquivAux D.descAlg D.toDescentDatum.equiv (fun _ _ => rfl)

@[simp] lemma algEquiv_tmul [Module.Flat R S] (s : S) (m : D.descAlg) :
    D.algEquiv (s ⊗ₜ[R] m) = s • (m : C) := rfl

end AlgebraDescentDatum

/-! ### Non-vacuity: the cofree algebra datum -/

variable (S) in
/-- **The cofree algebra descent datum** on the base change `S ⊗[R] D` of a
commutative `R`-algebra `D`.  It witnesses that `AlgebraDescentDatum` is not a
vacuous notion; `AlgebraDescentDatum.algEquiv` says every datum is of this
shape. -/
noncomputable def cofreeAlg (D : Type*) [CommRing D] [Algebra R D] :
    AlgebraDescentDatum R S (S ⊗[R] D) where
  gamma := Algebra.TensorProduct.map (AlgHom.id S S)
    (Algebra.TensorProduct.includeRight : D →ₐ[R] S ⊗[R] D)
  counit_gamma x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp [ha, hb]
  coassoc x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end Algebra

/-! ## 3. Functoriality: descent of morphisms of algebras -/

section Functoriality

variable {R S C₁ C₂ : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing C₁] [Algebra R C₁] [Algebra S C₁] [IsScalarTower R S C₁]
  [CommRing C₂] [Algebra R C₂] [Algebra S C₂] [IsScalarTower R S C₂]
  (D₁ : AlgebraDescentDatum R S C₁) (D₂ : AlgebraDescentDatum R S C₂)

/-- A homomorphism of `S`-algebras is a **morphism of descent data** if it
intertwines the two coactions. -/
def IsDescentHom (f : C₁ →ₐ[S] C₂) : Prop :=
  ∀ c, D₂.gamma (f c) = LinearMap.lTensor S ((f.toLinearMap).restrictScalars R) (D₁.gamma c)

/-- A morphism of descent data carries the descended subalgebra into the
descended subalgebra. -/
theorem mapsTo_descAlg {f : C₁ →ₐ[S] C₂} (hf : IsDescentHom D₁ D₂ f) {c : C₁}
    (hc : c ∈ D₁.descAlg) : f c ∈ D₂.descAlg := by
  rw [AlgebraDescentDatum.mem_descAlg] at hc ⊢
  rw [hf c, hc]
  simp

/-- **The descended homomorphism** of `R`-algebras. -/
noncomputable def descAlgHom {f : C₁ →ₐ[S] C₂} (hf : IsDescentHom D₁ D₂ f) :
    D₁.descAlg →ₐ[R] D₂.descAlg :=
  AlgHom.codRestrict ((f.restrictScalars R).comp (Subalgebra.val D₁.descAlg)) D₂.descAlg
    (fun c => mapsTo_descAlg D₁ D₂ hf c.2)

@[simp] lemma descAlgHom_coe {f : C₁ →ₐ[S] C₂} (hf : IsDescentHom D₁ D₂ f) (c : D₁.descAlg) :
    (descAlgHom D₁ D₂ hf c : C₂) = f (c : C₁) := rfl

/-- **The descended homomorphism has the given morphism as its base change**:
the square formed by the two comparison isomorphisms, the base change of the
descended homomorphism, and `f` commutes. -/
theorem descAlgHom_naturality [Module.Flat R S] {f : C₁ →ₐ[S] C₂} (hf : IsDescentHom D₁ D₂ f)
    (x : S ⊗[R] D₁.descAlg) :
    D₂.algEquiv (Algebra.TensorProduct.map (AlgHom.id S S) (descAlgHom D₁ D₂ hf) x)
      = f (D₁.algEquiv x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end Functoriality

end VasiuICM.FlatDescent
