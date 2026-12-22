import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Invariant.Defs

/-!
# Generic simultaneous base change on the exact nested tensor carrier

This is the generic production module requested by the run's central directive:

> Prove simultaneous base change on the exact tensor carriers once, then
> instantiate it twice.

Given an extension `B₀ → B₁` of `A`-algebras (packaged as a scalar tower
`A → B₀ → B₁`) and a base algebra `A → A'`, we form the **exact** nested tensor
carriers

```
C₀ := A' ⊗[A] B₀      C₁ := A' ⊗[A] B₁
```

and study the base-changed extension `C₀ → C₁`, the action of a finite group `Q`
on `C₁` induced from a `B₀`-linear action on `B₁`, its invariant ring, module
finiteness, and injectivity under flat base change.

Everything is generic commutative algebra: this module deliberately mentions no
Shimura varieties, Witt lifts, completions, or two-group towers.  The names use
the `simultaneousBaseChange*` prefix and are meant to be instantiated twice (once
for `A → A_p` and once for `A_p → R`).

## Main declarations

* `simultaneousBaseChangeMap` — the base-changed extension `C₀ →ₐ[A'] C₁`.
* `simultaneousBaseChangeAlgebra` — the induced `Algebra C₀ C₁` (via that map).
* `simultaneousBaseChangeActionA'` — the induced `A'`-algebra action on `C₁`.
* `simultaneousBaseChangeAction` — the same action, upgraded to `C₀`-linear.
* `simultaneousBaseChangeAction_tmul` — the pure-tensor formula.
* `simultaneousBaseChangeAction_fixes_lower` — fixedness of the image of `C₀`.
* `isInvariant_simultaneousBaseChange_of_card_isUnit` /
  `isInvariant_simultaneousBaseChange_orderTwo` — the invariant-ring theorems.
* `moduleFinite_simultaneousBaseChange` — genuine *relative* module finiteness
  (`Module.Finite B₀ B₁ → Module.Finite C₀ C₁`).
* `moduleFinite_simultaneousBaseChange_of_baseFinite` — the auxiliary variant
  whose hypothesis is `Module.Finite A B₁` (finiteness over the original base).
* `injective_simultaneousBaseChange_of_flat` — injectivity under flat base change.
-/

namespace VasiuICM.SimultaneousBaseChange

open scoped TensorProduct

universe uA uA' uB₀ uB₁ uQ

variable {A : Type uA} {A' : Type uA'} {B₀ : Type uB₀} {B₁ : Type uB₁} {Q : Type uQ}
  [CommRing A] [CommRing A'] [CommRing B₀] [CommRing B₁]
  [Algebra A A'] [Algebra A B₀] [Algebra A B₁]
  [Algebra B₀ B₁] [IsScalarTower A B₀ B₁] [Group Q]

/-! ## The exact lower-to-upper base-changed map -/

/-- The base-changed extension map `A' ⊗[A] B₀ →ₐ[A'] A' ⊗[A] B₁`, obtained by
tensoring the extension `B₀ → B₁` (the scalar-tower map) with `A'` on the left.
This is the exact carrier map of the run's central directive. -/
noncomputable def simultaneousBaseChangeMap :
    TensorProduct A A' B₀ →ₐ[A'] TensorProduct A A' B₁ :=
  Algebra.TensorProduct.map (AlgHom.id A' A') (IsScalarTower.toAlgHom A B₀ B₁)

@[simp]
theorem simultaneousBaseChangeMap_tmul (a' : A') (b₀ : B₀) :
    simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) (a' ⊗ₜ[A] b₀)
      = a' ⊗ₜ[A] algebraMap B₀ B₁ b₀ := by
  simp [simultaneousBaseChangeMap]

/-- The lower tensor inclusion `A' → C₀ → C₁`. -/
theorem simultaneousBaseChangeMap_includeLeft (a' : A') :
    simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) (a' ⊗ₜ[A] 1)
      = a' ⊗ₜ[A] 1 := by
  simp

/-- The upper tensor inclusion `B₀ → C₀ → C₁` recovers `1 ⊗ (algebraMap b₀)`. -/
theorem simultaneousBaseChangeMap_includeRight (b₀ : B₀) :
    simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) (1 ⊗ₜ[A] b₀)
      = 1 ⊗ₜ[A] algebraMap B₀ B₁ b₀ := by
  simp

/-- The `Algebra C₀ C₁` structure induced by `simultaneousBaseChangeMap`.  This is
the *only* `Algebra C₀ C₁` structure used in this module. -/
noncomputable instance simultaneousBaseChangeAlgebra :
    Algebra (TensorProduct A A' B₀) (TensorProduct A A' B₁) :=
  (simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁)).toRingHom.toAlgebra

theorem simultaneousBaseChange_algebraMap_eq (x : TensorProduct A A' B₀) :
    algebraMap (TensorProduct A A' B₀) (TensorProduct A A' B₁) x
      = simultaneousBaseChangeMap x := rfl

/-- The `A' → C₀ → C₁` scalar tower for the induced algebra structure. -/
instance simultaneousBaseChange_isScalarTower :
    IsScalarTower A' (TensorProduct A A' B₀) (TensorProduct A A' B₁) where
  smul_assoc a' c₀ y := by
    have hcomm : simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) (a' • c₀)
        = (algebraMap A' (TensorProduct A A' B₁) a') * simultaneousBaseChangeMap c₀ := by
      rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    rw [Algebra.smul_def (a' • c₀) y, simultaneousBaseChange_algebraMap_eq, hcomm, mul_assoc,
        Algebra.smul_def a' (c₀ • y), Algebra.smul_def c₀ y, simultaneousBaseChange_algebraMap_eq]

/-! ## The induced group action on the exact target carrier -/

/-- The `A'`-algebra action on `C₁ = A' ⊗[A] B₁` induced from a `B₀`-linear finite
group action on `B₁`, acting on the second tensor factor.  Each automorphism is
first restricted from `B₀`-linear to `A`-linear through the scalar tower. -/
noncomputable def simultaneousBaseChangeActionA' (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) :
    Q →* (TensorProduct A A' B₁ ≃ₐ[A'] TensorProduct A A' B₁) where
  toFun q := Algebra.TensorProduct.congr (AlgEquiv.refl) ((ρ q).restrictScalars A)
  map_one' := by
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.congr, AlgEquiv.restrictScalars_apply]
    | add u v hu hv => simp only [map_add, hu, hv]
  map_mul' q₁ q₂ := by
    apply AlgEquiv.ext; intro x
    rw [map_mul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.congr, AlgEquiv.restrictScalars_apply]
    | add u v hu hv => simp only [map_add, hu, hv]

@[simp]
theorem simultaneousBaseChangeActionA'_tmul (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) (q : Q)
    (a' : A') (b₁ : B₁) :
    simultaneousBaseChangeActionA' (A := A) (A' := A') ρ q (a' ⊗ₜ[A] b₁)
      = a' ⊗ₜ[A] ρ q b₁ := by
  simp [simultaneousBaseChangeActionA', Algebra.TensorProduct.congr,
    AlgEquiv.restrictScalars_apply]

/-- The `A'`-action fixes the image of the base-changed map `simultaneousBaseChangeMap`,
because every `ρ q` fixes the image of `B₀` in `B₁`. -/
theorem simultaneousBaseChangeActionA'_fixes_map (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) (q : Q)
    (x : TensorProduct A A' B₀) :
    simultaneousBaseChangeActionA' (A := A) (A' := A') ρ q
        (simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) x)
      = simultaneousBaseChangeMap x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      simp only [simultaneousBaseChangeMap, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
        id_eq, IsScalarTower.coe_toAlgHom', simultaneousBaseChangeActionA'_tmul,
        AlgEquiv.commutes]
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **The simultaneous base-change action, upgraded to the exact lower algebra
`C₀`.**  The underlying `A'`-algebra action is `simultaneousBaseChangeActionA'`,
and it is `C₀`-linear because it fixes the image of `C₀`. -/
noncomputable def simultaneousBaseChangeAction (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) :
    Q →* (TensorProduct A A' B₁ ≃ₐ[TensorProduct A A' B₀] TensorProduct A A' B₁) where
  toFun q :=
    { simultaneousBaseChangeActionA' (A := A) (A' := A') ρ q with
      commutes' := fun x => simultaneousBaseChangeActionA'_fixes_map ρ q x }
  map_one' := by
    apply AlgEquiv.ext; intro x
    show simultaneousBaseChangeActionA' (A := A) (A' := A') ρ 1 x = x
    rw [map_one]; rfl
  map_mul' q₁ q₂ := by
    apply AlgEquiv.ext; intro x
    show simultaneousBaseChangeActionA' (A := A) (A' := A') ρ (q₁ * q₂) x = _
    rw [map_mul]; rfl

/-- **Pure-tensor formula for the simultaneous base-change action:**
`q (a' ⊗ b₁) = a' ⊗ ρ q b₁`. -/
@[simp]
theorem simultaneousBaseChangeAction_tmul (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) (q : Q)
    (a' : A') (b₁ : B₁) :
    simultaneousBaseChangeAction (A := A) (A' := A') ρ q (a' ⊗ₜ[A] b₁)
      = a' ⊗ₜ[A] ρ q b₁ :=
  simultaneousBaseChangeActionA'_tmul ρ q a' b₁

/-- **The simultaneous base-change action fixes the exact lower carrier `C₀`.** -/
theorem simultaneousBaseChangeAction_fixes_lower (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) (q : Q)
    (x : TensorProduct A A' B₀) :
    simultaneousBaseChangeAction (A := A) (A' := A') ρ q
        (algebraMap (TensorProduct A A' B₀) (TensorProduct A A' B₁) x)
      = algebraMap (TensorProduct A A' B₀) (TensorProduct A A' B₁) x :=
  simultaneousBaseChangeActionA'_fixes_map ρ q x

/-! ## Invariant ring on the exact carrier -/

/-- **Invariants commute with simultaneous base change (Reynolds average).**
If `|Q|` is invertible in `A'` and `B₀ = B₁^Q`, then `C₀ = C₁^Q` for the
base-changed action.  The Reynolds average of a fixed pure tensor `a' ⊗ b₁` has
second factor the orbit sum `∑_q ρ q b₁`, which is `Q`-invariant in `B₁`, hence
comes from `B₀`; the averaged tensor therefore lies in the image of `C₀`. -/
theorem isInvariant_simultaneousBaseChange_of_card_isUnit [Fintype Q]
    (ρ : Q →* (B₁ ≃ₐ[B₀] B₁))
    (hInv : letI : MulSemiringAction Q B₁ := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant B₀ B₁ Q)
    (hCard : IsUnit (Fintype.card Q : A')) :
    letI : MulSemiringAction Q (TensorProduct A A' B₁) :=
      MulSemiringAction.compHom _ (simultaneousBaseChangeAction (A := A) (A' := A') ρ)
    Algebra.IsInvariant (TensorProduct A A' B₀) (TensorProduct A A' B₁) Q := by
  revert hInv hCard
  intro h_inv h_card
  letI : MulSemiringAction Q B₁ := MulSemiringAction.compHom _ ρ
  letI : MulSemiringAction Q (TensorProduct A A' B₁) :=
    MulSemiringAction.compHom _ (simultaneousBaseChangeAction (A := A) (A' := A') ρ)
  refine ⟨fun x hx => ?_⟩
  -- A Q-fixed element equals its Reynolds average `|Q|⁻¹ ∑_q q • x`.
  have hxavg : x = h_card.unit⁻¹.val •
      ∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q x := by
    have h_sum : ∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q x
        = (Fintype.card Q : A') • x := by
      have hfix : ∀ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q x = x :=
        fun q => hx q
      simp only [hfix]
      rw [Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul A' (Fintype.card Q) x]
    rw [h_sum, smul_smul]
    rw [IsUnit.val_inv_mul]
    rw [one_smul]
  -- The orbit sum of any element lies in the image of `C₀`.
  have h_sum_image : ∀ y : TensorProduct A A' B₁,
      ∃ r : TensorProduct A A' B₀,
        ∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q y
          = algebraMap (TensorProduct A A' B₀) (TensorProduct A A' B₁) r := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
        obtain ⟨b₀, hb₀⟩ := h_inv.isInvariant (∑ q : Q, ρ q b) (by
          intro g
          show (ρ g) (∑ q : Q, ρ q b) = ∑ q : Q, ρ q b
          rw [map_sum]
          have : ∑ q : Q, (ρ g) (ρ q b) = ∑ q : Q, (ρ (g * q)) b := by
            apply Finset.sum_congr rfl; intro q _; rw [map_mul]; rfl
          rw [this]
          exact Equiv.sum_comp (Equiv.mulLeft g) (fun q => (ρ q) b))
        refine ⟨a ⊗ₜ[A] b₀, ?_⟩
        rw [simultaneousBaseChange_algebraMap_eq, simultaneousBaseChangeMap_tmul, hb₀,
          TensorProduct.tmul_sum]
        apply Finset.sum_congr rfl; intro q _
        rw [simultaneousBaseChangeAction_tmul]
    | add u v hu hv =>
        obtain ⟨r, hr⟩ := hu
        obtain ⟨s, hs⟩ := hv
        refine ⟨r + s, ?_⟩
        have hsplit : ∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q (u + v)
            = (∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q u)
              + ∑ q : Q, simultaneousBaseChangeAction (A := A) (A' := A') ρ q v := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _; rw [map_add]
        rw [hsplit, hr, hs, map_add]
  obtain ⟨r, hr⟩ := h_sum_image x
  refine ⟨h_card.unit⁻¹.val • r, ?_⟩
  rw [hxavg, hr, simultaneousBaseChange_algebraMap_eq, simultaneousBaseChange_algebraMap_eq,
    map_smul]

/-! ## Regression tests (§8): unequal universes and two successive base changes

These `example`s check that the generic API instantiates with genuinely distinct
universes and, crucially, that the exact carrier of one base change is a valid
input to a *second* base change ("instantiate twice"), without any
tensor-associativity transport. -/

section RegressionTests

/-- Unequal universes: the map, action, and finiteness all elaborate. -/
noncomputable example {A : Type 0} {A' : Type 1} {B₀ : Type 2} {B₁ : Type 3} {Q : Type 4}
    [CommRing A] [CommRing A'] [CommRing B₀] [CommRing B₁]
    [Algebra A A'] [Algebra A B₀] [Algebra A B₁]
    [Algebra B₀ B₁] [IsScalarTower A B₀ B₁] [Group Q]
    (ρ : Q →* (B₁ ≃ₐ[B₀] B₁)) :
    (TensorProduct A A' B₀ →ₐ[A'] TensorProduct A A' B₁) ×
      (Q →* (TensorProduct A A' B₁ ≃ₐ[TensorProduct A A' B₀] TensorProduct A A' B₁)) :=
    (simultaneousBaseChangeMap, simultaneousBaseChangeAction ρ)

/-- **Two successive base changes.**  The exact carrier `C₁ = A' ⊗[A] B₁` of the
first base change, over `C₀ = A' ⊗[A] B₀`, is itself the input `B₁` of a second
base change along `A' → A''`, yielding `A'' ⊗[A'] C₁` over `A'' ⊗[A'] C₀`.  This
relies only on `simultaneousBaseChange_isScalarTower`. -/
noncomputable example {A : Type 0} {A' : Type 1} {A'' : Type 2} {B₀ : Type 3} {B₁ : Type 4}
    [CommRing A] [CommRing A'] [CommRing A''] [CommRing B₀] [CommRing B₁]
    [Algebra A A'] [Algebra A' A''] [Algebra A B₀] [Algebra A B₁]
    [Algebra B₀ B₁] [IsScalarTower A B₀ B₁] :
    TensorProduct A' A'' (TensorProduct A A' B₀)
      →ₐ[A''] TensorProduct A' A'' (TensorProduct A A' B₁) :=
  simultaneousBaseChangeMap
    (A := A') (A' := A'') (B₀ := TensorProduct A A' B₀) (B₁ := TensorProduct A A' B₁)

end RegressionTests

/-- **Order-two specialization of the simultaneous base-change invariant theorem.** -/
theorem isInvariant_simultaneousBaseChange_orderTwo [Fintype Q]
    (ρ : Q →* (B₁ ≃ₐ[B₀] B₁))
    (hInv : letI : MulSemiringAction Q B₁ := MulSemiringAction.compHom _ ρ;
      Algebra.IsInvariant B₀ B₁ Q)
    (hcard : Fintype.card Q = 2) (hTwo : IsUnit (2 : A')) :
    letI : MulSemiringAction Q (TensorProduct A A' B₁) :=
      MulSemiringAction.compHom _ (simultaneousBaseChangeAction (A := A) (A' := A') ρ)
    Algebra.IsInvariant (TensorProduct A A' B₀) (TensorProduct A A' B₁) Q := by
  apply isInvariant_simultaneousBaseChange_of_card_isUnit ρ hInv
  simpa [hcard] using! hTwo

/-! ## Module finiteness on the exact carrier -/

/-- **Module finiteness over the original base is preserved by simultaneous base
change.**  If `B₁` is module-finite over `A` (the *original* base, not `B₀`), then
`C₁ = A' ⊗[A] B₁` is module-finite over `C₀ = A' ⊗[A] B₀`.  Proof: `C₁` is
module-finite over `A'` by base change of `Module.Finite A B₁`, and
`A' → C₀ → C₁` is a scalar tower, so restricting scalars along `A' → C₀` keeps
finiteness.

Note: the hypothesis here is `Module.Finite A B₁`, i.e. finiteness of the upper
ring over the *original* base `A`, which is strictly stronger than the relative
hypothesis `Module.Finite B₀ B₁`.  The genuine relative statement is
`moduleFinite_simultaneousBaseChange`. -/
theorem moduleFinite_simultaneousBaseChange_of_baseFinite [Module.Finite A B₁] :
    Module.Finite (TensorProduct A A' B₀) (TensorProduct A A' B₁) := by
  haveI : Module.Finite A' (TensorProduct A A' B₁) := Module.Finite.base_change A A' B₁
  exact Module.Finite.of_restrictScalars_finite A' (TensorProduct A A' B₀)
    (TensorProduct A A' B₁)

/-- **Genuine relative module finiteness is preserved by simultaneous base
change.**  If `B₁` is module-finite over `B₀` (the *relative* hypothesis), then
`C₁ = A' ⊗[A] B₁` is module-finite over `C₀ = A' ⊗[A] B₀` for the algebra
structure induced by `simultaneousBaseChangeMap`.

This is the advertised relative base-change theorem: it needs neither
`Module.Finite A B₁` nor `IsNoetherianRing A`.  If `S ⊆ B₁` is a finite
`B₀`-spanning set, then `{1 ⊗ s | s ∈ S}` spans `C₁` over `C₀`, using the
identity `a' ⊗ (b₀ • s) = (a' ⊗ b₀) • (1 ⊗ s)`. -/
theorem moduleFinite_simultaneousBaseChange [Module.Finite B₀ B₁] :
    Module.Finite (TensorProduct A A' B₀) (TensorProduct A A' B₁) := by
  classical
  obtain ⟨S, hS⟩ := (Module.finite_def.mp (inferInstance : Module.Finite B₀ B₁))
  rw [Submodule.eq_top_iff'] at hS
  refine Module.finite_def.mpr ⟨S.image (fun s => (1 : A') ⊗ₜ[A] s), ?_⟩
  rw [Submodule.eq_top_iff']
  intro x
  set N : Submodule (TensorProduct A A' B₀) (TensorProduct A A' B₁) :=
    Submodule.span _ (↑(S.image (fun s => (1 : A') ⊗ₜ[A] s)))
  -- The generators `1 ⊗ s` (for `s` in the finite `B₀`-spanning set `S`) lie in `N`.
  have hgen : ∀ s ∈ S, ((1 : A') ⊗ₜ[A] s : TensorProduct A A' B₁) ∈ N := by
    intro s hs
    apply Submodule.subset_span
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨s, hs, rfl⟩
  -- Key identity: `(1 ⊗ c) • (a' ⊗ y) = a' ⊗ (c • y)` for the `C₀`-action on `C₁`.
  have hsmulC0 : ∀ (c : B₀) (a' : A') (y : B₁),
      (((1 : A') ⊗ₜ[A] c : TensorProduct A A' B₀) • (a' ⊗ₜ[A] y : TensorProduct A A' B₁))
        = a' ⊗ₜ[A] (c • y) := by
    intro c a' y
    rw [Algebra.smul_def, simultaneousBaseChange_algebraMap_eq, simultaneousBaseChangeMap,
      Algebra.TensorProduct.map_tmul]
    simp only [AlgHom.coe_id, id_eq, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [Algebra.smul_def]
  -- Key identity: `(a' ⊗ 1) • (1 ⊗ y) = a' ⊗ y`.
  have hsmulA' : ∀ (a' : A') (y : B₁),
      (((a' : A') ⊗ₜ[A] 1 : TensorProduct A A' B₀) • ((1 : A') ⊗ₜ[A] y : TensorProduct A A' B₁))
        = a' ⊗ₜ[A] y := by
    intro a' y
    rw [Algebra.smul_def, simultaneousBaseChange_algebraMap_eq, simultaneousBaseChangeMap,
      Algebra.TensorProduct.map_tmul]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  -- Every pure tensor `a' ⊗ b₁` lies in `N`, by `B₀`-span induction on `b₁`.
  have key : ∀ b₁ : B₁, ∀ a' : A', (a' ⊗ₜ[A] b₁ : TensorProduct A A' B₁) ∈ N := by
    intro b₁
    have hmem : b₁ ∈ Submodule.span B₀ (↑S : Set B₁) := hS b₁
    induction hmem using Submodule.span_induction with
    | mem s hs => intro a'; rw [← hsmulA' a' s]; exact N.smul_mem _ (hgen s hs)
    | zero => intro a'; simp
    | add u v hu hv ihu ihv =>
        intro a'; rw [TensorProduct.tmul_add]; exact N.add_mem (ihu a') (ihv a')
    | smul c u hu ihu =>
        intro a'; rw [← hsmulC0 c a' u]; exact N.smul_mem _ (ihu a')
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact key b a
  | add u v hu hv => exact N.add_mem hu hv

/-- **Regression (§3): the genuine relative theorem depends only on the relative
hypothesis.**  In this context the *only* finiteness assumption available is
`Module.Finite B₀ B₁`; there is no `Module.Finite A B₁` and no
`IsNoetherianRing A`.  The genuine relative theorem must still elaborate. -/
example {A : Type 0} {A' : Type 1} {B₀ : Type 2} {B₁ : Type 3}
    [CommRing A] [CommRing A'] [CommRing B₀] [CommRing B₁]
    [Algebra A A'] [Algebra A B₀] [Algebra A B₁]
    [Algebra B₀ B₁] [IsScalarTower A B₀ B₁] [Module.Finite B₀ B₁] :
    Module.Finite (TensorProduct A A' B₀) (TensorProduct A A' B₁) :=
  moduleFinite_simultaneousBaseChange

/-! ## Injectivity under flat base change -/

/-- **Injectivity is preserved by flat simultaneous base change.**
If `A'` is flat over `A` and the extension `B₀ → B₁` is injective, then the
base-changed map `C₀ → C₁` is injective.  This is `Module.Flat.lTensor` applied to
`simultaneousBaseChangeMap`, which agrees with `LinearMap.lTensor A'` of the
scalar-tower map. -/
theorem injective_simultaneousBaseChange_of_flat [Module.Flat A A']
    (hf : Function.Injective (algebraMap B₀ B₁)) :
    Function.Injective
      (simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁)) := by
  have hf' : Function.Injective
      ((IsScalarTower.toAlgHom A B₀ B₁).toLinearMap : B₀ →ₗ[A] B₁) := by
    intro x y hxy
    apply hf
    simpa [IsScalarTower.coe_toAlgHom'] using! hxy
  have hlt := Module.Flat.lTensor_preserves_injective_linearMap
    (M := A') ((IsScalarTower.toAlgHom A B₀ B₁).toLinearMap : B₀ →ₗ[A] B₁) hf'
  have hcoe : ∀ x : TensorProduct A A' B₀,
      simultaneousBaseChangeMap (A := A) (A' := A') (B₀ := B₀) (B₁ := B₁) x
        = LinearMap.lTensor A' ((IsScalarTower.toAlgHom A B₀ B₁).toLinearMap) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [simultaneousBaseChangeMap]
    | add u v hu hv => simp [map_add, hu, hv]
  intro x y hxy
  apply hlt
  rw [← hcoe, ← hcoe]
  exact hxy

end VasiuICM.SimultaneousBaseChange
