import RequestProject.Crystalline.AbelianIsogeny
import RequestProject.Crystalline.TorsionOfTorsion
import RequestProject.Crystalline.PDivisibleGroup
import RequestProject.Crystalline.Examples

/-!
# The `p`-divisible group of an abelian scheme

This module assembles the actual Barsotti–Tate group

```text
A[p^∞] : PDivisibleGroup S p
```

of an arbitrary `AbelianSchemeCore S`, the object Va3, §5.2.2 attaches to the
abelian scheme `A` before passing to Dieudonné/crystalline realisations.

Every field of `VasiuICM.PDivisibleGroup` is filled by an actual construction or
an actual theorem proved in this project:

| field | source |
|---|---|
| `stage n` | the actual torsion scheme `A[p^n]` |
| `transition n` | the actual closed immersion `A[p^n] ⟶ A[p^(n+1)]` |
| `transition_hom`, `transition_isClosedImmersion` | proved in `PDivisibleTower` |
| `killed_by` | `torsion_mulByN_self` (proved in `TorsionHom`) |
| `torsionIso` | `pTorsionIso`, the actual isomorphism `A[p^n] ≅ A[p^(n+1)][p^n]` |
| `torsionIso_comp_incl` | `pTorsionIso_hom_comp_incl` |
| `finiteLocallyFree` | `isFiniteLocallyFreeMorphism_torsion_of_isogeny` |

Only the last one is not unconditional: it needs the single classical input
`VasiuICM.AbelianSchemeCore.IsogenyTheorem A p`, i.e. that the **actual**
morphism `[p] : A ⟶ A` is flat and locally quasi-finite.  Accordingly the
construction is named `pDivisibleGroup_of_isogeny`.  Note that primality of `p`
is *not* used anywhere.

## Main declarations

* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny` — the actual
  `p`-divisible group of an abelian scheme.
* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny_stage` /
  `_transition` — its stages and transitions are the actual torsion schemes and
  the actual transition morphisms.
* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny_toTorsionTowerData` —
  the underlying tower is the actual tower of `PDivisibleTower`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S) (p : ℕ)

/-- **The actual `p`-divisible group `A[p^∞]` of an abelian scheme.**

Its stages are the actual torsion schemes `A[p^n]`, its transitions the actual
closed immersions, its exactness data the actual isomorphisms
`A[p^n] ≅ A[p^(n+1)][p^n]`.

The single external input is the classical isogeny theorem for the actual
morphism `[p] : A ⟶ A` (`VasiuICM.AbelianSchemeCore.IsogenyTheorem`); it enters
only through finite local freeness of the stages, and only for `n = p` (all
higher powers are obtained by composition).  Primality of `p` is not needed. -/
def pDivisibleGroup_of_isogeny (h : A.IsogenyTheorem p) : PDivisibleGroup S p where
  stage n := A.torsionStage p n
  finiteLocallyFree n := isFiniteLocallyFreeMorphism_torsion_of_isogeny (h.pow n)
  transition n := A.torsionTransition p n
  transition_hom _ := A.toCommGroupSchemeOver.torsionMap_comp_struct _
  transition_isClosedImmersion _ :=
    A.toCommGroupSchemeOver.isClosedImmersion_torsionMap _
  killed_by n := A.toCommGroupSchemeOver.torsion_mulByN_self (p ^ n)
  torsionIso n := A.pTorsionIso p n
  torsionIso_comp_incl n := A.pTorsionIso_hom_comp_incl p n

@[simp] lemma pDivisibleGroup_of_isogeny_stage (h : A.IsogenyTheorem p) (n : ℕ) :
    (A.pDivisibleGroup_of_isogeny p h).stage n = A.torsion (p ^ n) := rfl

@[simp] lemma pDivisibleGroup_of_isogeny_transition (h : A.IsogenyTheorem p) (n : ℕ) :
    (A.pDivisibleGroup_of_isogeny p h).transition n = A.torsionTransition p n := rfl

/-- The tower underlying the constructed `p`-divisible group is the actual
`p`-divisible torsion tower of `RequestProject/Crystalline/PDivisibleTower.lean`;
no stage is arbitrary supplied data. -/
lemma pDivisibleGroup_of_isogeny_toTorsionTowerData (h : A.IsogenyTheorem p) :
    (A.pDivisibleGroup_of_isogeny p h).toTorsionTowerData
      = A.pDivisibleTorsionTower p := rfl

end AbelianSchemeCore

/-! ### Non-vacuity: the trivial abelian scheme -/

namespace Examples

variable (S : Scheme.{u}) (p : ℕ)

/-- **The isogeny theorem is actually true for the trivial abelian scheme**:
multiplication by `n` is the identity of `S`, which is flat and locally
quasi-finite.  Hence the classical input of
`VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny` is non-vacuous. -/
theorem trivialAbelianScheme_isogenyTheorem (n : ℕ) :
    (trivialAbelianScheme S).IsogenyTheorem n := by
  have h : (trivialAbelianScheme S).toCommGroupSchemeOver.mulByN n = 𝟙 S :=
    CommGroupSchemeOver.trivial_mulByN S n
  exact ⟨by rw [h]; exact MorphismProperty.id_mem _ _,
    by rw [h]; exact MorphismProperty.id_mem _ _⟩

/-- The actual `p`-divisible group of the trivial abelian scheme, obtained from
the general construction (not from the hand-made trivial example). -/
def trivialAbelianSchemePDivisibleGroup : PDivisibleGroup S p :=
  (trivialAbelianScheme S).pDivisibleGroup_of_isogeny p
    (trivialAbelianScheme_isogenyTheorem S p)

end Examples

end VasiuICM
