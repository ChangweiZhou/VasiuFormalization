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
* `VasiuICM.AbelianSchemeCore.surjective_mulByN_of_flat` — a flat `[n]` on an
  abelian scheme is surjective (properness + openness + connected fibres).
* `VasiuICM.AbelianSchemeCore.pDivisibleGroup_of_isogeny_isBarsottiTate` —
  `A[p^∞]` satisfies the `p`-divisibility condition
  `VasiuICM.PDivisibleGroup.IsBarsottiTate`, with no input beyond
  `IsogenyTheorem A p`.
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

/-! ### `A[p^∞]` is Barsotti–Tate -/

variable {A p}

/-- **A flat multiplication map on an abelian scheme is surjective.**

`[n] : A ⟶ A` is proper (`isProper_mulByN`), so its image is closed; if it is
flat it is also open (flat + locally of finite presentation, Mathlib's
`UniversallyOpen.of_flat`).  The image contains the identity section.  For a
point `x` of `A` over `s ∈ S`, the geometric fibre `A ×_S Spec \bar κ(s)` is
connected (`AbelianSchemeCore.connected_fibres`), and the preimage of the
image of `[n]` in it is a nonempty clopen subset, hence everything; since the
fibre maps onto the points of `A` over `s`, `x` lies in the image. -/
theorem surjective_mulByN_of_flat (A : AbelianSchemeCore S) (n : ℕ)
    (hflat : Flat (A.toCommGroupSchemeOver.mulByN n)) :
    Surjective (A.toCommGroupSchemeOver.mulByN n) := by
  haveI := hflat
  set f := A.toCommGroupSchemeOver.mulByN n with hf
  have hopen : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  constructor
  intro x
  let s := A.hom x
  let K := AlgebraicClosure (S.residueField s)
  let t : Spec (CommRingCat.of K) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K)) ≫ S.fromSpecResidueField s
  haveI := A.connected_fibres K t
  let y : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  have hy : t y = s := by
    simp only [t, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply _ _
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := t) x y hy.symm
  have hone : A.hom (A.one s) = s := by
    rw [← Scheme.Hom.comp_apply, A.one_hom]; rfl
  obtain ⟨z0, hz0, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.hom) (g := t)
    (A.one s) y (by rw [hone, hy])
  let V : Set (Limits.pullback A.hom t : Scheme.{u}) := ⇑(pullback.fst A.hom t) ⁻¹' Set.range ⇑f
  have hV : IsClopen V :=
    ⟨hclosed.preimage (pullback.fst A.hom t).continuous,
      hopen.preimage (pullback.fst A.hom t).continuous⟩
  have hV0 : z0 ∈ V := by
    refine ⟨A.one s, ?_⟩
    show f (A.one s) = _
    rw [hz0, hf, ← Scheme.Hom.comp_apply, CommGroupSchemeOver.one_comp_mulByN]
  have hzV : z ∈ V := by
    rw [hV.eq_univ ⟨z0, hV0⟩]; trivial
  simpa only [V, Set.mem_preimage, hz] using! hzV

/-- The isogeny theorem for `[n]` makes `[n]` surjective (no further input). -/
theorem IsogenyTheorem.surjective {n : ℕ} (h : A.IsogenyTheorem n) :
    Surjective (A.toCommGroupSchemeOver.mulByN n) :=
  surjective_mulByN_of_flat A n h.1

variable (A p)

/-- **The square exhibiting `[p] : A[p^{n+1}] ⟶ A[p^n]` as the base change of
`[p] : A ⟶ A`** along the closed immersion `A[p^n] ⟶ A`. -/
theorem pDivisibleGroup_of_isogeny_pMul_isPullback (h : A.IsogenyTheorem p) (n : ℕ) :
    IsPullback (A.torsionIncl (p ^ (n + 1))) ((A.pDivisibleGroup_of_isogeny p h).pMul n)
      (A.toCommGroupSchemeOver.mulByN p) (A.torsionIncl (p ^ n)) := by
  set G := A.pDivisibleGroup_of_isogeny p h
  have hincl : A.torsionIncl (p ^ n) = G.transition n ≫ A.torsionIncl (p ^ (n + 1)) :=
    (A.toCommGroupSchemeOver.torsionMap_comp_incl (Nat.pow_dvd_pow p n.le_succ)).symm
  have hsq : A.torsionIncl (p ^ (n + 1)) ≫ A.toCommGroupSchemeOver.mulByN p =
      G.pMul n ≫ A.torsionIncl (p ^ n) := by
    rw [hincl, G.pMul_comp_transition_assoc]
    exact (A.toCommGroupSchemeOver.torsion_mulByN_comp_torsionIncl _ p).symm
  have hbot : IsPullback (A.torsionIncl (p ^ n)) (A.torsion (p ^ n)).hom
      (A.toCommGroupSchemeOver.mulByN (p ^ n)) A.one :=
    IsPullback.of_hasPullback _ _
  refine IsPullback.of_bot ?_ hsq hbot
  have h1 : G.pMul n ≫ (A.torsion (p ^ n)).hom = (A.torsion (p ^ (n + 1))).hom :=
    G.pMul_comp_hom n
  have h2 : A.toCommGroupSchemeOver.mulByN p ≫ A.toCommGroupSchemeOver.mulByN (p ^ n) =
      A.toCommGroupSchemeOver.mulByN (p ^ (n + 1)) := by
    rw [← CommGroupSchemeOver.mulByN_mul, ← pow_succ']
  rw [h1, h2]
  exact IsPullback.of_hasPullback _ _

/-- **`A[p^∞]` is a Barsotti–Tate group.**

`[p] : A[p^{n+1}] ⟶ A[p^n]` is the base change of `[p] : A ⟶ A`
(`pDivisibleGroup_of_isogeny_pMul_isPullback`), which is flat by the isogeny
theorem and surjective by `surjective_mulByN_of_flat`; both properties are
stable under base change.  No hypothesis beyond `IsogenyTheorem A p` is used. -/
theorem pDivisibleGroup_of_isogeny_isBarsottiTate (h : A.IsogenyTheorem p) :
    (A.pDivisibleGroup_of_isogeny p h).IsBarsottiTate where
  flat_pMul n :=
    MorphismProperty.of_isPullback (P := @Flat)
      (A.pDivisibleGroup_of_isogeny_pMul_isPullback p h n) h.1
  surjective_pMul n :=
    MorphismProperty.of_isPullback (P := @Surjective)
      (A.pDivisibleGroup_of_isogeny_pMul_isPullback p h n) h.surjective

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
