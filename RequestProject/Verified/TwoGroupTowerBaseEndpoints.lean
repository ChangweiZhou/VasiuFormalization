import RequestProject.Verified.StageBaseAlgebra
import RequestProject.Verified.GaloisPropagation

/-!
# Base-compatible endpoint equivalences of the `2`-group tower
(new-prompt Round: Prompt 1)

`StageBaseAlgebra.lean` equips every invariant stage `A_i = B^{H_i}` with a
canonical `A`-algebra structure `T.stageBaseAlgebra i`.  This module upgrades the
verified ring-level tower maps and endpoint equivalences of
`TwoGroupTowerAlgebra.lean` to genuine `A`-**algebra** maps/equivalences, so that
the canonical completed raw-stage tower can be assembled by base change along
`A → A_p → R`.

Contents:

* `TwoGroupTower.stageInclAlgHom` — the stage inclusion `A_i → B` as an
  `A`-algebra map (underlying ring hom is `T.stageIncl i`), from
  `T.stageIncl_isScalarTower`.
* `TwoGroupTower.adjacentAlgHom` — the adjacent map `A_i → A_{i+1}` as an
  `A`-algebra map (underlying ring hom `T.adjacentHom hi`), from
  `T.stageBaseHom_comp_adjacentHom`; with `stageInclAlgHom_comp_adjacentAlgHom`.
* `TwoGroupTower.zeroBaseAlgEquiv` — **the true zero-stage equivalence**
  `A ≃ₐ[A] A_0`, requiring invariant-ring data `FiniteGroupQuotientData A B G`
  (Issue A): `T.zeroEquiv` alone identifies `A_0` with `B^G`, *not* with `A`.
  The forward map is the base algebra map; injectivity from
  `Dquot.algebraMap_injective`, surjectivity from `Dquot.isInvariant`.
* `TwoGroupTower.zeroStageToBaseAlgEquiv` — the inverse orientation `A_0 ≃ₐ[A] A`.
* `TwoGroupTower.lastBaseAlgEquiv` — the terminal equivalence `A_n ≃ₐ[A] B`
  (underlying ring equivalence `T.lastEquiv`).
-/

namespace VasiuICM.Verified

namespace TwoGroupTower

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **The stage inclusion as an `A`-algebra map** `A_i →ₐ[A] B`.

Its underlying ring hom is `T.stageIncl i`; the `A`-linearity is exactly the
scalar tower `A → A_i → B` recorded by `T.stageIncl_isScalarTower i`. -/
noncomputable def stageInclAlgHom (T : TwoGroupTower B G) (i : ℕ) :
    letI := T.stageBaseAlgebra (A := A) i
    StageRing T i →ₐ[A] B := by
  letI := T.stageBaseAlgebra (A := A) i
  letI : Algebra (StageRing T i) B := (stageIncl T i).toAlgebra
  haveI := T.stageIncl_isScalarTower (A := A) i
  exact IsScalarTower.toAlgHom A (StageRing T i) B

@[simp] theorem stageInclAlgHom_apply (T : TwoGroupTower B G) (i : ℕ)
    (x : StageRing T i) :
    letI := T.stageBaseAlgebra (A := A) i
    T.stageInclAlgHom (A := A) i x = stageIncl T i x := rfl

/-- **The adjacent map as an `A`-algebra map** `A_i →ₐ[A] A_{i+1}`.

Its underlying ring hom is `T.adjacentHom hi`; `A`-linearity is
`T.stageBaseHom_comp_adjacentHom hi` (the adjacent map commutes with the base
structure). -/
noncomputable def adjacentAlgHom (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n) :
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i + 1)
    StageRing T i →ₐ[A] StageRing T (i + 1) := by
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  exact
    { T.adjacentHom hi with
      commutes' := fun a => by
        exact RingHom.congr_fun (T.stageBaseHom_comp_adjacentHom (A := A) hi) a }

@[simp] theorem adjacentAlgHom_apply (T : TwoGroupTower B G) {i : ℕ} (hi : i < T.n)
    (x : StageRing T i) :
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i + 1)
    T.adjacentAlgHom (A := A) hi x = adjacentHom T hi x := rfl

/-- **Compatibility of `stageInclAlgHom` and `adjacentAlgHom`** as `A`-algebra
maps: `A_i → A_{i+1} → B` equals `A_i → B`. -/
theorem stageInclAlgHom_comp_adjacentAlgHom (T : TwoGroupTower B G) {i : ℕ}
    (hi : i < T.n) :
    letI := T.stageBaseAlgebra (A := A) i
    letI := T.stageBaseAlgebra (A := A) (i + 1)
    (T.stageInclAlgHom (A := A) (i + 1)).comp (T.adjacentAlgHom (A := A) hi)
      = T.stageInclAlgHom (A := A) i := by
  letI := T.stageBaseAlgebra (A := A) i
  letI := T.stageBaseAlgebra (A := A) (i + 1)
  ext x
  simp only [AlgHom.comp_apply, stageInclAlgHom_apply, adjacentAlgHom_apply]
  exact stageIncl_adjacentHom_apply T hi x

/-- **The true zero-stage equivalence** `A ≃ₐ[A] A_0` (Issue A).

Requires invariant-ring data `Dquot : FiniteGroupQuotientData A B G`, since
`T.zeroEquiv` alone only identifies `A_0 = B^{H_0}` with `B^G`, not with `A`.
The forward map is the base algebra map `A → A_0`; it is bijective:

* injective from `Dquot.algebraMap_injective` (via the inclusion into `B`);
* surjective from `Dquot.isInvariant` (every `G`-fixed element of `B` — and every
  element of `A_0 = B^{H_0} = B^{⊤}` is such — lies in the image of `A`). -/
noncomputable def zeroBaseAlgEquiv (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G) :
    letI := T.stageBaseAlgebra (A := A) 0
    A ≃ₐ[A] StageRing T 0 := by
  letI := T.stageBaseAlgebra (A := A) 0
  refine AlgEquiv.ofBijective (Algebra.ofId A (StageRing T 0)) ⟨?_, ?_⟩
  · -- injectivity
    intro a a' h
    apply Dquot.algebraMap_injective
    have h2 : stageIncl T 0 (algebraMap A (StageRing T 0) a)
        = stageIncl T 0 (algebraMap A (StageRing T 0) a') := congrArg _ h
    simpa [Algebra.ofId, stageBaseHom] using! h2
  · -- surjectivity
    haveI := Dquot.isInvariant
    rintro s
    -- (s : B) is fixed by all of G, since H 0 = ⊤
    have hfix : ∀ g : G, g • (s : B) = (s : B) := by
      intro g
      have : (⟨g, by rw [T.H_zero]; trivial⟩ : T.H 0) • (s : B) = (s : B) :=
        s.2 ⟨g, by rw [T.H_zero]; trivial⟩
      simpa using! this
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) (s : B) hfix
    refine ⟨a, Subtype.ext ?_⟩
    show ((stageBaseHom T 0 a : StageRing T 0) : B) = (s : B)
    rw [stageBaseHom_coe]
    exact ha

@[simp] theorem zeroBaseAlgEquiv_apply (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G) (a : A) :
    letI := T.stageBaseAlgebra (A := A) 0
    T.zeroBaseAlgEquiv Dquot a = algebraMap A (StageRing T 0) a := rfl

/-- **The inverse orientation of the zero-stage equivalence** `A_0 ≃ₐ[A] A`. -/
noncomputable def zeroStageToBaseAlgEquiv (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G) :
    letI := T.stageBaseAlgebra (A := A) 0
    StageRing T 0 ≃ₐ[A] A := by
  letI := T.stageBaseAlgebra (A := A) 0
  exact (T.zeroBaseAlgEquiv Dquot).symm

/-- **The terminal-stage equivalence over `A`** `A_n ≃ₐ[A] B`.

Its underlying ring equivalence is `T.lastEquiv`; `A`-linearity holds because both
base maps become `algebraMap A B` (the base hom `A → A_n` followed by
`lastEquiv` is `stageIncl`, whose value on `stageBaseHom` is `algebraMap A B`). -/
noncomputable def lastBaseAlgEquiv (T : TwoGroupTower B G) :
    letI := T.stageBaseAlgebra (A := A) T.n
    StageRing T T.n ≃ₐ[A] B := by
  letI := T.stageBaseAlgebra (A := A) T.n
  exact
    { T.lastEquiv with
      commutes' := fun a => by
        show T.lastEquiv (algebraMap A (StageRing T T.n) a) = algebraMap A B a
        rw [show (algebraMap A (StageRing T T.n) a) = stageBaseHom T T.n a from rfl]
        rw [lastEquiv_apply]
        exact stageBaseHom_coe T T.n a }

@[simp] theorem lastBaseAlgEquiv_apply (T : TwoGroupTower B G)
    (x : StageRing T T.n) :
    letI := T.stageBaseAlgebra (A := A) T.n
    T.lastBaseAlgEquiv (A := A) x = stageIncl T T.n x := rfl

@[simp] theorem lastBaseAlgEquiv_algebraMap (T : TwoGroupTower B G) (a : A) :
    letI := T.stageBaseAlgebra (A := A) T.n
    T.lastBaseAlgEquiv (A := A) (algebraMap A (StageRing T T.n) a)
      = algebraMap A B a := by
  letI := T.stageBaseAlgebra (A := A) T.n
  exact (T.lastBaseAlgEquiv (A := A)).commutes a

end TwoGroupTower

end VasiuICM.Verified
