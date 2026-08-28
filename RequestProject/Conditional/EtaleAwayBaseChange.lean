import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import RequestProject.Conditional.ActualCompletedLocalTheorem
import RequestProject.Conditional.LocalizedProductFactor

/-!
# Generic away-localization / tensor base-change (production)

This module proves the single generic fact behind the three former
base-change gaps:

> away localization commutes with tensor-product base change,

packaged as stability of `EtaleAwayFromUniformizer` under arbitrary base change.

This is production infrastructure imported by verified modules; it was moved
out of `RequestProject/Scratch/AwayTensorBaseChange.lean` (new-prompt Prompt 1,
§5) so that no preferred production module imports a `Scratch` file.  The only
regression/compile experiments (with genuinely unequal universes) remain in
`RequestProject/Scratch/EtaleAwayUniverseRegression.lean`.

The decisive Mathlib inputs (pinned to `v4.28.0`) are recorded in
`AWAY_TENSOR_BASE_CHANGE_API_AUDIT.md`:

* `Algebra.isPushout_of_isLocalization` and `Algebra.IsPushout.equiv`
  (a localization of a ring is the pushout / base change of the ring);
* `Algebra.TensorProduct.congr` and `Algebra.TensorProduct.cancelBaseChange`;
* `Algebra.Etale.baseChange` and `Algebra.Etale.of_equiv`.

The comparison
`A'[1/s] ⊗_{A[1/s]} B[1/s] ≃ (A' ⊗_A B)[1/s]`
is assembled from two localization pushouts (`A → A[1/s]` tensored with `B`, and
`A' → A'[1/s]` tensored with `A' ⊗_A B`) glued by two base-change cancellations.

Because a hand-rolled algebra ascription on the concrete term
`TensorProduct A A' B` triggers an `OreLocalization` semiring diamond (see the
audit), the away-map algebra instance is built through the generic, reducible
helper `awayAlgebra`, whose body is elaborated over generic ring parameters and
is definitionally the instance used inside `EtaleAwayFromUniformizer`.
-/

open scoped TensorProduct

namespace VasiuICM.Conditional

universe uR uE uF

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **Diamond-safe away-map algebra instance.**  Built over generic ring
parameters `R`, `E` so that the `OreLocalization` semiring instance is fixed
before specialization; this avoids the elaboration diamond that appears when the
algebra is ascribed directly on the concrete term `TensorProduct A A' B`.  It is
`@[reducible]`, hence definitionally the instance installed inside the predicate
`EtaleAwayFromUniformizer`. -/
@[reducible] noncomputable def awayAlgebra {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] (π : R) :
    Algebra (Localization.Away π) (Localization.Away (algebraMap R E π)) :=
  (Localization.awayMap (algebraMap R E) π).toAlgebra

/-- **Scalar tower for the away-map algebra.**  `R → R[1/π] → E[1/π]` is a scalar
tower, where the middle-to-top map is `awayAlgebra`. -/
theorem awayAlgebra_isScalarTower {R E : Type*} [CommRing R] [CommRing E]
    [Algebra R E] (π : R) :
    letI := awayAlgebra (E := E) π
    IsScalarTower R (Localization.Away π) (Localization.Away (algebraMap R E π)) := by
  letI := awayAlgebra (E := E) π
  apply IsScalarTower.of_algebraMap_eq; intro x
  show _ = (Localization.awayMap (algebraMap R E) π) (algebraMap R (Localization.Away π) x)
  rw [IsScalarTower.algebraMap_apply R E (Localization.Away (algebraMap R E π)) x,
    Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

/-- **Generic étale-away base change (pushout form).**  If `As → Bs` is étale and
the square `As → A's`, `As → Bs`, `A's → Ts`, `Bs → Ts` is a pushout (i.e.
`Ts ≃ A's ⊗[As] Bs`), then `A's → Ts` is étale.  This is `Algebra.Etale.baseChange`
followed by transport across `Algebra.IsPushout.equiv`.  All rings are abstract,
so it is free of the `OreLocalization` diamond.  (Kept as a reusable statement of
the abstract principle behind `EtaleAwayFromUniformizer.baseChange`.) -/
theorem etaleAway_baseChange_generic
    {As A's Bs Ts : Type*}
    [CommRing As] [CommRing A's] [CommRing Bs] [CommRing Ts]
    [Algebra As A's] [Algebra As Bs] [Algebra As Ts]
    [Algebra A's Ts] [Algebra Bs Ts]
    [IsScalarTower As A's Ts] [IsScalarTower As Bs Ts]
    [Algebra.IsPushout As A's Bs Ts]
    (h : Algebra.Etale As Bs) :
    Algebra.Etale A's Ts := by
  haveI : Algebra.Etale As Bs := h
  haveI : Algebra.Etale A's (TensorProduct As A's Bs) := Algebra.Etale.baseChange As Bs A's
  exact Algebra.Etale.of_equiv (Algebra.IsPushout.equiv As A's Bs Ts)

namespace EtaleAwayFromUniformizer

/-- **Étale-away is stable under arbitrary base change (Prompt 1, §4).**

If `A → B` is étale away from `s : A`, then the base change `A' → A' ⊗[A] B` is
étale away from the image `algebraMap A A' s`.

Mathematically: `A'[1/s] ⊗_{A[1/s]} B[1/s] ≃ (A' ⊗_A B)[1/s]`, so étaleness of
`A[1/s] → B[1/s]` base-changes along `A[1/s] → A'[1/s]` and transports across the
equivalence.

Proof architecture (Prompt 1, §4):
1. from `h`, `Algebra.Etale (Localization.Away s) (Localization.Away (algebraMap A B s))`;
2. base change along `Localization.Away s → Localization.Away (algebraMap A A' s)`
   via `Algebra.Etale.baseChange`, giving étaleness of the tensor product
   `A'[1/s] ⊗_{A[1/s]} B[1/s]`;
3. identify this tensor product with `(A' ⊗_A B)[1/s]` using two localization
   pushouts (`Algebra.IsPushout.equiv`) glued by `Algebra.TensorProduct.congr`
   and `Algebra.TensorProduct.cancelBaseChange`;
4. finish with `Algebra.Etale.of_equiv`. -/
theorem baseChange
    {A A' B : Type*}
    [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B]
    (s : A)
    (h : EtaleAwayFromUniformizer A B s) :
    EtaleAwayFromUniformizer A'
      (TensorProduct A A' B)
      (algebraMap A A' s) := by
  set s' := algebraMap A A' s
  set T := TensorProduct A A' B
  letI iAsA's := awayAlgebra (R := A) (E := A') s
  letI iAsBs := awayAlgebra (R := A) (E := B) s
  letI iA'sTs := awayAlgebra (R := A') (E := T) s'
  haveI tAsA's := awayAlgebra_isScalarTower (R := A) (E := A') s
  haveI tAsBs := awayAlgebra_isScalarTower (R := A) (E := B) s
  haveI tA'sTs := awayAlgebra_isScalarTower (R := A') (E := T) s'
  haveI : Algebra.Etale (Localization.Away s) (Localization.Away (algebraMap A B s)) := h
  -- pushout `A → A[1/s]` tensored with `B` : `A[1/s] ⊗_A B ≃ B[1/s]`
  haveI locBs : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers s))
      (Localization.Away (algebraMap A B s)) := by
    rw [Algebra.algebraMapSubmonoid_powers]; infer_instance
  haveI pb1 : Algebra.IsPushout A (Localization.Away s) B (Localization.Away (algebraMap A B s)) :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers s) (Localization.Away s) B
      (Localization.Away (algebraMap A B s))).symm
  -- pushout `A' → A'[1/s'] ` tensored with `T = A' ⊗_A B` : `A'[1/s'] ⊗_{A'} T ≃ T[1/s']`
  haveI locTs : IsLocalization (Algebra.algebraMapSubmonoid T (Submonoid.powers s'))
      (Localization.Away (algebraMap A' T s')) := by
    rw [Algebra.algebraMapSubmonoid_powers]; infer_instance
  haveI pb2 : Algebra.IsPushout A' (Localization.Away s') T (Localization.Away (algebraMap A' T s')) :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers s') (Localization.Away s') T
      (Localization.Away (algebraMap A' T s'))).symm
  -- the comparison `A'[1/s'] ⊗_{A[1/s]} B[1/s] ≃ₐ[A'[1/s']] T[1/s']`
  let e1 := Algebra.TensorProduct.congr
      (AlgEquiv.refl (R := Localization.Away s') (A₁ := Localization.Away s'))
      (Algebra.IsPushout.equiv A (Localization.Away s) B
        (Localization.Away (algebraMap A B s))).symm
  let e2 := Algebra.TensorProduct.cancelBaseChange A (Localization.Away s) (Localization.Away s')
      (Localization.Away s') B
  let e3 := (Algebra.TensorProduct.cancelBaseChange A A' (Localization.Away s')
      (Localization.Away s') B).symm
  let e4 := Algebra.IsPushout.equiv A' (Localization.Away s') T
      (Localization.Away (algebraMap A' T s'))
  have e := e1.trans (e2.trans (e3.trans e4))
  haveI : Algebra.Etale (Localization.Away s')
      (TensorProduct (Localization.Away s) (Localization.Away s')
        (Localization.Away (algebraMap A B s))) :=
    Algebra.Etale.baseChange (Localization.Away s) (Localization.Away (algebraMap A B s))
      (Localization.Away s')
  exact Algebra.Etale.of_equiv e

/-- **Transport of etale-away across a whole-algebra equivalence (Prompt 2, section 4).**
An `R`-algebra equivalence `E ≃ₐ[R] F` induces the localized-target equivalence via
`localization_pi_equiv_of_algEquiv`, across which etaleness away from the
uniformizer transports.  This is the `localizedTargetEquiv` route requested by
Prompt 2.

Universe-polymorphic (new-prompt Prompt 1, §3): `R`, `E`, `F` live in three
genuinely independent universes `uR`, `uE`, `uF`.  The source and target of the
equivalence are no longer forced to share a universe. -/
theorem of_algEquiv
    {R : Type uR} {E : Type uE} {F : Type uF} [CommRing R] [CommRing E] [CommRing F]
    [Algebra R E] [Algebra R F] (π : R)
    (e : E ≃ₐ[R] F)
    (h : EtaleAwayFromUniformizer R E π) :
    EtaleAwayFromUniformizer R F π :=
  EtaleAwayFromUniformizer.of_equiv π (localization_pi_equiv_of_algEquiv e π) h

/-- **Étale-away transports across equality of the base element (Prompt 2, §2).**
If `s = t` in `R`, then étaleness away from `s` is étaleness away from `t`.  A
trivial rewrite, isolated so downstream code can match a derived uniformizer with
a stored one. -/
theorem congr_uniformizer
    {R : Type uR} {E : Type uE} [CommRing R] [CommRing E] [Algebra R E]
    {s t : R} (h : s = t)
    (hs : EtaleAwayFromUniformizer R E s) :
    EtaleAwayFromUniformizer R E t := h ▸ hs

end EtaleAwayFromUniformizer

end VasiuICM.Conditional
