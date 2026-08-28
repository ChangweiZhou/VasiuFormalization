import RequestProject.Verified.AdjacentStageProperties
import Mathlib

/-!
# The adjacent quotient action as algebra automorphisms
(protocol/new-prompt §2)

The verified action `adjacentQuotientAction : Q_i →* RingAut (A_{i+1})`
(`RequestProject/Verified/AdjacentQuotientAction.lean`) is upgraded here to a
homomorphism into **algebra** automorphisms over the base stage `A_i`:

```
adjacentQuotientAlgAction :
  AdjacentQuotient T i hi →*
    (StageRing T (i + 1) ≃ₐ[StageRing T i] StageRing T (i + 1))
```

The key input is that every automorphism `adjacentQuotientAction q` fixes the
image of `A_i = B^{H_i}` inside `A_{i+1} = B^{H_{i+1}}`
(`adjacentQuotientAction_fixes_base`), which is exactly `A_i`-linearity of the
action.  This is packaged as an `SMulCommClass` so that Mathlib's
`MulSemiringAction.toAlgAut` produces the algebra-automorphism action.

Main declarations:

* `TwoGroupTower.adjacentQuotientAction_fixes_base` — each `q ∈ Q_i` fixes the
  image `adjacentHom a` of every `a ∈ A_i`.
* `TwoGroupTower.adjacentQuotientAlgAction` — the algebra-automorphism action
  `Q_i →* (A_{i+1} ≃ₐ[A_i] A_{i+1})`.
* `TwoGroupTower.adjacentQuotientAlgAction_toRingEquiv` — its underlying ring
  equivalence agrees with `adjacentQuotientAction`.
* `TwoGroupTower.adjacentQuotientAlgAction_mk` — compatibility with quotient
  representatives.

This is essential infrastructure for lifting the action to fraction fields and
for the localization steps.
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {B G : Type*} [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- **Every quotient automorphism fixes the base image** (new-prompt §2).

For `q ∈ Q_i` and `a ∈ A_i = B^{H_i}`, the automorphism `adjacentQuotientAction q`
fixes the image `adjacentHom a ∈ A_{i+1}`.  Indeed `q = ⟦g⟧` for some `g ∈ H_i`,
and the underlying `B`-value is `(g:G) • (a:B) = a` because `a` is `H_i`-fixed. -/
theorem adjacentQuotientAction_fixes_base (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (q : AdjacentQuotient T i hi)
    (a : StageRing T i) :
    adjacentQuotientAction T hi q (adjacentHom T hi a) = adjacentHom T hi a := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [adjacentQuotientAction_mk]
    apply Subtype.ext
    rw [restrictedStageHom_apply_coe]
    -- underlying value of `adjacentHom a` is `(a : B)`, fixed by `g ∈ H_i`
    exact a.2 ⟨(g : G), g.2⟩

/-- **The `Q_i`-action is `A_i`-linear**, packaged as an `SMulCommClass` for the
`compHom` action.  Auxiliary to `adjacentQuotientAlgAction`. -/
theorem adjacentQuotient_smulCommClass (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
      MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
    SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  refine ⟨fun q a x => ?_⟩
  show adjacentQuotientAction T hi q (adjacentHom T hi a * x)
    = adjacentHom T hi a * adjacentQuotientAction T hi q x
  rw [map_mul, adjacentQuotientAction_fixes_base]

/-- **The adjacent quotient action as algebra automorphisms** (new-prompt §2).

The order-two quotient `Q_i = H_i / H_{i+1}` acts on `A_{i+1}` by `A_i`-algebra
automorphisms.  Built from `adjacentQuotientAction` via Mathlib's
`MulSemiringAction.toAlgAut`, using the `A_i`-linearity
`adjacentQuotient_smulCommClass`. -/
noncomputable def adjacentQuotientAlgAction (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    AdjacentQuotient T i hi →*
      (StageRing T (i+1) ≃ₐ[StageRing T i] StageRing T (i+1)) :=
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  letI : MulSemiringAction (AdjacentQuotient T i hi) (StageRing T (i+1)) :=
    MulSemiringAction.compHom _ (adjacentQuotientAction T hi)
  letI : SMulCommClass (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1)) :=
    adjacentQuotient_smulCommClass T hi
  MulSemiringAction.toAlgAut (AdjacentQuotient T i hi) (StageRing T i) (StageRing T (i+1))

/-- The value of the algebra action agrees with the ring-aut action. -/
@[simp]
theorem adjacentQuotientAlgAction_apply (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (q : AdjacentQuotient T i hi)
    (x : StageRing T (i+1)) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    (adjacentQuotientAlgAction T hi q x : StageRing T (i+1))
      = adjacentQuotientAction T hi q x := rfl

/-- **The underlying ring equivalence agrees with `adjacentQuotientAction`**
(new-prompt §2). -/
theorem adjacentQuotientAlgAction_toRingEquiv (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (q : AdjacentQuotient T i hi) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    (adjacentQuotientAlgAction T hi q).toRingEquiv = adjacentQuotientAction T hi q := by
  letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
  exact RingEquiv.ext fun x => rfl

/-- **Compatibility with quotient representatives** (new-prompt §2).

The algebra action on a coset `⟦g⟧` agrees with the restricted `H_i`-action of
`g`. -/
theorem adjacentQuotientAlgAction_mk (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    [hN : ((T.H (i+1)).subgroupOf (T.H i)).Normal] (g : T.H i) (x : StageRing T (i+1)) :
    letI : Algebra (StageRing T i) (StageRing T (i+1)) := (adjacentHom T hi).toAlgebra
    (adjacentQuotientAlgAction T hi (QuotientGroup.mk g) x : StageRing T (i+1))
      = restrictedStageHom T hi g x := by
  rw [adjacentQuotientAlgAction_apply, adjacentQuotientAction_mk]

end TwoGroupTower

end VasiuICM.Verified
