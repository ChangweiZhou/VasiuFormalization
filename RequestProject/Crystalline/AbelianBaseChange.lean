import RequestProject.Crystalline.TorsionBaseChange

/-!
# Base change of abelian schemes and of their `p`-divisible groups

This module completes §7 of the Barsotti–Tate round: an actual abelian scheme
`A/S` base changes to an actual abelian scheme `A ×_S T` over `T`, the classical
isogeny input base changes with it, and the resulting `p`-divisible group over
`T` has, stage by stage, the actual base changes `A[p^n] ×_S T` of the stages of
`A[p^∞]` (`RequestProject/Crystalline/TorsionBaseChange.lean`).

The two geometric ingredients are proved, not assumed:

* smoothness and properness of `A ×_S T ⟶ T` are Mathlib's base-change
  stability of `Smooth` and `IsProper`;
* geometric connectedness of the fibres is transported along the actual
  isomorphism of actual schemes `(A ×_S T) ×_T Spec K ≅ A ×_S Spec K`
  (pasting of pullback squares).

For the isogeny input, the actual square

```text
A ×_S T  --[n]-->  A ×_S T
   |                  |
   A     --[n]-->     A
```

is shown to be an actual pullback square, so flatness and local
quasi-finiteness of `[n]` on `A` give the same for `[n]` on `A ×_S T`.

## Main declarations

* `VasiuICM.CommGroupSchemeOver.isPullback_mulByN_baseChange`
* `VasiuICM.AbelianSchemeCore.baseChange` — the base changed abelian scheme.
* `VasiuICM.AbelianSchemeCore.IsogenyTheorem.baseChange`
* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_baseChange` — the `p`-divisible
  group of `A ×_S T`.
* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_baseChange_stageIso` — its stages
  are the actual base changes of the stages of `A[p^∞]`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace CommGroupSchemeOver

variable {S T : Scheme.{u}} (G : CommGroupSchemeOver S) (g : T ⟶ S) (n : ℕ)

/-- **Multiplication by `n` on a base change is the base change of
multiplication by `n`**, as an actual pullback square of actual schemes. -/
theorem isPullback_mulByN_baseChange :
    IsPullback ((G.baseChange g).mulByN n) (pullback.fst G.hom g)
      (pullback.fst G.hom g) (G.mulByN n) := by
  have hright : IsPullback (pullback.snd G.hom g) (pullback.fst G.hom g) g G.hom :=
    (IsPullback.of_hasPullback G.hom g).flip
  have hbig : IsPullback ((G.baseChange g).mulByN n ≫ pullback.snd G.hom g)
      (pullback.fst G.hom g) g (G.mulByN n ≫ G.hom) := by
    have h1 : (G.baseChange g).mulByN n ≫ pullback.snd G.hom g
        = pullback.snd G.hom g := by
      show (G.baseChange g).mulByN n ≫ (G.baseChange g).hom = (G.baseChange g).hom
      exact (G.baseChange g).mulByN_comp_hom n
    rw [h1, G.mulByN_comp_hom n]
    exact hright
  exact IsPullback.of_right hbig (G.mulByN_baseChange g n) hright

/-- Flatness of `[n]` is inherited by the base change, because `[n]` on the base
change is an actual base change of `[n]`. -/
theorem flat_mulByN_baseChange (h : Flat (G.mulByN n)) :
    Flat ((G.baseChange g).mulByN n) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (G.isPullback_mulByN_baseChange g n).flip h

/-- Local quasi-finiteness of `[n]` is inherited by the base change. -/
theorem locallyQuasiFinite_mulByN_baseChange (h : LocallyQuasiFinite (G.mulByN n)) :
    LocallyQuasiFinite ((G.baseChange g).mulByN n) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (G.isPullback_mulByN_baseChange g n).flip h

end CommGroupSchemeOver

namespace AbelianSchemeCore

variable {S T : Scheme.{u}} (A : AbelianSchemeCore S) (g : T ⟶ S)

/-- **The base change `A ×_S T` of an actual abelian scheme is an actual abelian
scheme over `T`.**

Smoothness and properness are Mathlib's base-change stability; connectedness of
the geometric fibres is transported along the actual isomorphism
`(A ×_S T) ×_T Spec K ≅ A ×_S Spec K` obtained by pasting pullback squares. -/
def baseChange : AbelianSchemeCore T where
  toCommGroupSchemeOver := A.toCommGroupSchemeOver.baseChange g
  smooth_hom := by
    show Smooth (pullback.snd A.hom g)
    infer_instance
  isProper_hom := by
    show IsProper (pullback.snd A.hom g)
    infer_instance
  connected_fibres := by
    intro K _ _ s
    have hleft : IsPullback
        (pullback.fst (A.toCommGroupSchemeOver.baseChange g).hom s)
        (pullback.snd (A.toCommGroupSchemeOver.baseChange g).hom s)
        (pullback.snd A.hom g) s :=
      IsPullback.of_hasPullback _ _
    have hright : IsPullback (pullback.fst A.hom g) (pullback.snd A.hom g) A.hom g :=
      IsPullback.of_hasPullback _ _
    have hbig := hleft.paste_horiz hright
    have e := hbig.isoPullback
    haveI := A.connected_fibres K (s ≫ g)
    let h := Scheme.homeoOfIso e
    exact h.symm.surjective.connectedSpace h.symm.continuous

@[simp] lemma baseChange_toCommGroupSchemeOver :
    (A.baseChange g).toCommGroupSchemeOver = A.toCommGroupSchemeOver.baseChange g := rfl

@[simp] lemma baseChange_carrier :
    (A.baseChange g).carrier = Limits.pullback A.hom g := rfl

@[simp] lemma baseChange_hom :
    (A.baseChange g).hom = pullback.snd A.hom g := rfl

/-- **The classical isogeny input base changes**: if `[n]` is flat and locally
quasi-finite on `A`, it is so on `A ×_S T`.  Hence the `p`-divisible group of
the base change exists as soon as that of `A` does. -/
theorem IsogenyTheorem.baseChange {n : ℕ} (h : A.IsogenyTheorem n) :
    (A.baseChange g).IsogenyTheorem n :=
  ⟨A.toCommGroupSchemeOver.flat_mulByN_baseChange g n h.1,
    A.toCommGroupSchemeOver.locallyQuasiFinite_mulByN_baseChange g n h.2⟩

variable (p : ℕ)

/-- **The actual `p`-divisible group of the base changed abelian scheme.** -/
def pDivisibleGroup_baseChange (h : A.IsogenyTheorem p) : PDivisibleGroup T p :=
  (A.baseChange g).pDivisibleGroup_of_isogeny p (IsogenyTheorem.baseChange A g h)

/-- **Base change compatibility of the `p`-divisible group**: the `n`-th stage
of `(A ×_S T)[p^∞]` is actually isomorphic to the actual base change
`A[p^n] ×_S T` of the `n`-th stage of `A[p^∞]`. -/
def pDivisibleGroup_baseChange_stageIso (h : A.IsogenyTheorem p) (n : ℕ) :
    ((A.pDivisibleGroup_baseChange g p h).stage n).carrier
      ≅ Limits.pullback ((A.pDivisibleGroup_of_isogeny p h).stage n).hom g :=
  A.toCommGroupSchemeOver.torsionBaseChangeIso (p ^ n) g

end AbelianSchemeCore

end VasiuICM
