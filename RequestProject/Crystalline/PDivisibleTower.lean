import RequestProject.Crystalline.AbelianSchemeCore

/-!
# The actual `p`-divisible torsion tower of an abelian scheme

This module constructs, for an actual commutative group scheme `G/S` and in
particular for an actual abelian scheme `A/S`, the actual tower

```text
A[p] → A[p²] → A[p³] → ⋯
```

of actual torsion schemes, with actual transition morphisms (closed immersions
when the structure morphism is separated) and the actual morphisms induced by
multiplication by `p`, going the other way.

The stages of the tower are **definitions** obtained from the actual kernel
schemes `A[p^n]` of `RequestProject/Crystalline/TorsionScheme.lean`; no scheme
is supplied as arbitrary data.

This is the concrete geometric object underlying "the `p`-divisible group of
`A`" of Va3, §5.2.2; the abstract Barsotti–Tate carrier, which additionally
requires the finite-local-freeness theorem and the fppf exactness statement, is
kept separate in `RequestProject/Crystalline/PDivisibleGroup.lean`.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.torsionMap` — the actual morphism
  `G[m] ⟶ G[m']` for `m ∣ m'`.
* `VasiuICM.CommGroupSchemeOver.torsionMulBy` — the actual morphism
  `G[m·k] ⟶ G[m]` induced by multiplication by `k`.
* `VasiuICM.TorsionTowerData` — the carrier of a tower of commutative group
  schemes with actual transition morphisms.
* `VasiuICM.AbelianSchemeCore.pDivisibleTorsionTower` — the actual tower
  `n ↦ A[p^n]` of an abelian scheme.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)

/-- The identity section is killed by multiplication by `n`. -/
lemma one_comp_mulByN (n : ℕ) : G.one ≫ G.mulByN n = G.one := by
  have h1 : (1 : 𝟙_ (Over S) ⟶ G.overObj) = η[G.overObj] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over S))) (𝟙 _), Category.id_comp]
  have h : (1 : 𝟙_ (Over S) ⟶ G.overObj) ≫ G.mulByNOver n = 1 := MonObj.one_comp _
  rw [h1] at h
  exact congrArg CommaMorphism.left h

/-- **The actual inclusion `G[m] ⟶ G[m']` for `m ∣ m'`.** -/
def torsionMap {m m' : ℕ} (h : m ∣ m') : G.torsionCarrier m ⟶ G.torsionCarrier m' :=
  pullback.lift (G.torsionIncl m) (G.torsionStruct m) (by
    obtain ⟨k, rfl⟩ := h
    rw [G.mulByN_mul, ← Category.assoc, G.torsionIncl_comp_mulByN, Category.assoc,
      G.one_comp_mulByN])

@[simp] lemma torsionMap_comp_incl {m m' : ℕ} (h : m ∣ m') :
    G.torsionMap h ≫ G.torsionIncl m' = G.torsionIncl m :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionMap_comp_struct {m m' : ℕ} (h : m ∣ m') :
    G.torsionMap h ≫ G.torsionStruct m' = G.torsionStruct m :=
  pullback.lift_snd _ _ _

/-- **The transition morphisms of the torsion tower are actual closed
immersions** whenever the structure morphism of `G` is separated. -/
instance isClosedImmersion_torsionMap [IsSeparated G.hom] {m m' : ℕ} (h : m ∣ m') :
    IsClosedImmersion (G.torsionMap h) := by
  haveI : IsClosedImmersion (G.torsionMap h ≫ G.torsionIncl m') := by
    rw [G.torsionMap_comp_incl h]; infer_instance
  exact IsClosedImmersion.of_comp (G.torsionMap h) (G.torsionIncl m')

/-- **The actual morphism `G[m·k] ⟶ G[m]` induced by multiplication by `k`.** -/
def torsionMulBy (k : ℕ) {m m' : ℕ} (h : m' = m * k) :
    G.torsionCarrier m' ⟶ G.torsionCarrier m :=
  pullback.lift (G.torsionIncl m' ≫ G.mulByN k) (G.torsionStruct m') (by
    subst h
    rw [Category.assoc, ← G.mulByN_mul, Nat.mul_comm k m, ← G.torsionIncl_comp_mulByN])

@[simp] lemma torsionMulBy_comp_incl (k : ℕ) {m m' : ℕ} (h : m' = m * k) :
    G.torsionMulBy k h ≫ G.torsionIncl m = G.torsionIncl m' ≫ G.mulByN k :=
  pullback.lift_fst _ _ _

@[simp] lemma torsionMulBy_comp_struct (k : ℕ) {m m' : ℕ} (h : m' = m * k) :
    G.torsionMulBy k h ≫ G.torsionStruct m = G.torsionStruct m' :=
  pullback.lift_snd _ _ _

/-- Multiplication by `k` kills `G[k]`: the composite `G[k] ⟶ G ⟶ G` with `[k]`
is the trivial morphism, an actual equality of scheme morphisms. -/
lemma torsionIncl_comp_mulByN_self (k : ℕ) :
    G.torsionIncl k ≫ G.mulByN k = G.torsionStruct k ≫ G.one :=
  G.torsionIncl_comp_mulByN k

end CommGroupSchemeOver

/-! ### Towers -/

/-- **Carrier of a tower of commutative group schemes over `S`**: a sequence of
actual commutative group schemes together with actual transition morphisms of
schemes over `S`.

The stages of the towers constructed in this file are always *definitions*
(the actual torsion schemes `A[p^n]`), never arbitrary supplied data. -/
structure TorsionTowerData (S : Scheme.{u}) where
  /-- The stages of the tower. -/
  stage : ℕ → CommGroupSchemeOver S
  /-- The transition morphisms of the tower. -/
  transition : ∀ n, (stage n).carrier ⟶ (stage (n + 1)).carrier
  /-- The transition morphisms are morphisms over the base. -/
  transition_hom : ∀ n, transition n ≫ (stage (n + 1)).hom = (stage n).hom
  /-- The transition morphisms are closed immersions. -/
  transition_isClosedImmersion : ∀ n, IsClosedImmersion (transition n)

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S) (p : ℕ)

/-- The `n`-th stage `A[p^n]` of the `p`-divisible torsion tower, an actual
commutative group scheme over `S`. -/
def torsionStage (n : ℕ) : CommGroupSchemeOver S := A.torsion (p ^ n)

@[simp] lemma torsionStage_carrier (n : ℕ) :
    (A.torsionStage p n).carrier = A.toCommGroupSchemeOver.torsionCarrier (p ^ n) := rfl

@[simp] lemma torsionStage_hom (n : ℕ) :
    (A.torsionStage p n).hom = A.toCommGroupSchemeOver.torsionStruct (p ^ n) := rfl

/-- The actual transition morphism `A[p^n] ⟶ A[p^(n+1)]`. -/
def torsionTransition (n : ℕ) :
    (A.torsionStage p n).carrier ⟶ (A.torsionStage p (n + 1)).carrier :=
  A.toCommGroupSchemeOver.torsionMap (pow_dvd_pow p n.le_succ)

/-- The actual morphism `A[p^(n+1)] ⟶ A[p^n]` induced by multiplication by `p`. -/
def torsionMulByP (n : ℕ) :
    (A.torsionStage p (n + 1)).carrier ⟶ (A.torsionStage p n).carrier :=
  A.toCommGroupSchemeOver.torsionMulBy p (pow_succ p n)

/-- The transition morphisms are compatible with the inclusions into `A`. -/
@[simp] lemma torsionTransition_comp_incl (n : ℕ) :
    A.torsionTransition p n ≫ A.toCommGroupSchemeOver.torsionIncl (p ^ (n + 1))
      = A.toCommGroupSchemeOver.torsionIncl (p ^ n) :=
  A.toCommGroupSchemeOver.torsionMap_comp_incl _

/-- **Compatibility of the tower with multiplication by `p`**: on `A[p^(n+1)]`
the morphism induced by `[p]` is, after inclusion into `A`, actual
multiplication by `p`. -/
@[simp] lemma torsionMulByP_comp_incl (n : ℕ) :
    A.torsionMulByP p n ≫ A.toCommGroupSchemeOver.torsionIncl (p ^ n)
      = A.toCommGroupSchemeOver.torsionIncl (p ^ (n + 1))
        ≫ A.toCommGroupSchemeOver.mulByN p :=
  A.toCommGroupSchemeOver.torsionMulBy_comp_incl _ _

/-- The morphisms induced by multiplication by `p` are morphisms over the base. -/
@[simp] lemma torsionMulByP_comp_hom (n : ℕ) :
    A.torsionMulByP p n ≫ (A.torsionStage p n).hom = (A.torsionStage p (n + 1)).hom :=
  A.toCommGroupSchemeOver.torsionMulBy_comp_struct _ _

/-- **The actual `p`-divisible torsion tower of an abelian scheme.**

Its stages are the actual torsion schemes `A[p^n]`, its transitions are the
actual closed immersions `A[p^n] ⟶ A[p^(n+1)]`.  This is the concrete geometric
object standing behind "the `p`-divisible group of `A`" in Va3, §5.2.2. -/
def pDivisibleTorsionTower : TorsionTowerData S where
  stage n := A.torsionStage p n
  transition n := A.torsionTransition p n
  transition_hom _ := A.toCommGroupSchemeOver.torsionMap_comp_struct _
  transition_isClosedImmersion _ :=
    A.toCommGroupSchemeOver.isClosedImmersion_torsionMap _

@[simp] lemma pDivisibleTorsionTower_stage (n : ℕ) :
    (A.pDivisibleTorsionTower p).stage n = A.torsion (p ^ n) := rfl

@[simp] lemma pDivisibleTorsionTower_transition (n : ℕ) :
    (A.pDivisibleTorsionTower p).transition n = A.torsionTransition p n := rfl

end AbelianSchemeCore

end VasiuICM
