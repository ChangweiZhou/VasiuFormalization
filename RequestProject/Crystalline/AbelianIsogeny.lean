import RequestProject.Crystalline.TorsionHom
import RequestProject.Crystalline.PDivisibleTower
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Multiplication by `n` on an abelian scheme, and finite local freeness of `A[n]`

The finite-locally-free hypothesis on the torsion schemes `A[p^n]` was carried
by the single broad statement

```text
AbelianSchemeTorsionFiniteFlatTheorem A p
```

of `RequestProject/Crystalline/AbelianSchemeCore.lean`.  This module removes it
from the Vasiu pathway by decomposing it into its actual mathematical
ingredients, all of them statements about the **actual** morphism
`[n] : A ⟶ A`, and by proving everything that the pinned Mathlib allows:

* `[n]` is an actual **proper** morphism (Mathlib's `IsProper.of_comp`, using
  that `A ⟶ S` is proper hence separated);
* `[n]` is actually **locally of finite presentation**
  (`VasiuICM.locallyOfFinitePresentation_of_comp`, the scheme form of
  Stacks 01TS proved here from `RingHom.FinitePresentation.of_comp_finiteType`,
  applied to the smooth structure morphism);
* `[n]` is actually **finite** as soon as it is locally quasi-finite
  (Mathlib's Zariski main theorem
  `IsFinite.of_isProper_of_locallyQuasiFinite`);
* the actual torsion scheme `A[n] ⟶ S` is the actual base change of `[n]` along
  the identity section, so it inherits finiteness, flatness and finite
  presentation (`isFiniteLocallyFreeMorphism_torsion_of_isogeny`).

What remains is exactly one classical theorem about abelian schemes, isolated
as `VasiuICM.AbelianSchemeCore.IsogenyTheorem`:

```text
[n] : A ⟶ A is flat and locally quasi-finite
```

(i.e. `[n]` is an isogeny; over a field this is Mumford, *Abelian Varieties*,
§6, and in the relative case it is the standard fibrewise-flatness argument).
Neither flatness of `[n]` nor finiteness of its fibres is available in the
pinned Mathlib, and nothing here assumes them: they are carried as an explicit
hypothesis.  Moreover the hypothesis is only ever needed for `n = p`: it
propagates to all powers `p^k` by `IsogenyTheorem.pow`, since `[p^k]` is the
actual `k`-fold composite of `[p]`.

## Main declarations

* `VasiuICM.locallyOfFinitePresentation_of_comp` — Stacks 01TS.
* `VasiuICM.AbelianSchemeCore.isProper_mulByN`
* `VasiuICM.AbelianSchemeCore.locallyOfFinitePresentation_mulByN`
* `VasiuICM.AbelianSchemeCore.isFinite_mulByN_of_locallyQuasiFinite`
* `VasiuICM.AbelianSchemeCore.IsogenyTheorem` — the isolated classical input.
* `VasiuICM.AbelianSchemeCore.IsogenyTheorem.pow`
* `VasiuICM.AbelianSchemeCore.isFiniteLocallyFreeMorphism_torsion_of_isogeny`
* `VasiuICM.AbelianSchemeCore.torsionFiniteFlat_of_isogeny` — the old broad
  boundary is a *consequence* of the sharp one.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace VasiuICM

/-! ### Cancellation for locally-finitely-presented morphisms -/

/-- **Stacks 01TS.**  If `f ≫ g` is locally of finite presentation and `g` is
locally of finite type, then `f` is locally of finite presentation.

Mathlib (as pinned) has the ring-theoretic statement
`RingHom.FinitePresentation.of_comp_finiteType` but not its scheme form; the
reduction to the affine case is the standard Zariski-local one, copied from the
structure of `AlgebraicGeometry.HasRingHomProperty.of_comp`.

This is what makes multiplication by `n` on an abelian scheme locally of finite
presentation, without assuming it. -/
theorem locallyOfFinitePresentation_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : LocallyOfFiniteType g) (h : LocallyOfFinitePresentation (f ≫ g)) :
    LocallyOfFinitePresentation f := by
  wlog hZ : IsAffine Z generalizing X Y Z
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))]
    intro U
    haveI hgi := hg
    have H := IsZariskiLocalAtTarget.restrict h U.1
    rw [morphismRestrict_comp] at H
    exact this _ _ inferInstance H inferInstance
  wlog hY : IsAffine Y generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (iSup_affineOpens_eq_top Y)]
    intro U
    haveI hgi := hg
    have H := HasRingHomProperty.comp_of_isOpenImmersion (P := @LocallyOfFinitePresentation)
      (f ⁻¹ᵁ U.1).ι (f ≫ g) h
    rw [← morphismRestrict_ι_assoc] at H
    exact this _ _ inferInstance H inferInstance
  wlog hX : IsAffine X generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation) _
      (iSup_affineOpens_eq_top X)]
    intro U
    have H := HasRingHomProperty.comp_of_isOpenImmersion (P := @LocallyOfFinitePresentation)
      U.1.ι (f ≫ g) h
    rw [← Category.assoc] at H
    exact this _ H inferInstance
  haveI hgi := hg
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)] at h ⊢
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)] at hg
  exact RingHom.FinitePresentation.of_comp_finiteType _ h hg

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S) (n : ℕ)

/-- **Multiplication by `n` on an abelian scheme is proper.**

It is an actual morphism over the proper (hence separated) structure morphism,
so Mathlib's `IsProper.of_comp` applies.  Nothing is assumed. -/
instance isProper_mulByN : IsProper (A.toCommGroupSchemeOver.mulByN n) := by
  haveI : IsProper (A.toCommGroupSchemeOver.mulByN n ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.mulByN_comp_hom n]; infer_instance
  exact IsProper.of_comp _ A.hom

/-- **Multiplication by `n` on an abelian scheme is locally of finite
presentation**, by Stacks 01TS applied to the smooth structure morphism.
Nothing is assumed. -/
instance locallyOfFinitePresentation_mulByN :
    LocallyOfFinitePresentation (A.toCommGroupSchemeOver.mulByN n) := by
  refine locallyOfFinitePresentation_of_comp _ A.hom inferInstance ?_
  rw [A.toCommGroupSchemeOver.mulByN_comp_hom n]
  infer_instance

/-- **Multiplication by `n` on an abelian scheme is finite as soon as it is
locally quasi-finite**, by Mathlib's form of Zariski's main theorem together
with the properness proved above. -/
theorem isFinite_mulByN_of_locallyQuasiFinite
    (h : LocallyQuasiFinite (A.toCommGroupSchemeOver.mulByN n)) :
    IsFinite (A.toCommGroupSchemeOver.mulByN n) :=
  haveI := h
  IsFinite.of_isProper_of_locallyQuasiFinite _

/-! ### The isolated classical input -/

/-- **The isogeny theorem for abelian schemes**, as a statement about the
*actual* morphism `[n] : A ⟶ A`: multiplication by `n` is flat and locally
quasi-finite.

This is the sole external classical input of the abelian → Barsotti–Tate
bridge.  It is never assumed as an axiom: it is carried as an explicit
hypothesis by every construction that uses it, and it is proved outright for
the trivial abelian scheme in `RequestProject/Crystalline/Examples.lean`.

Together with `isProper_mulByN` and `locallyOfFinitePresentation_mulByN` it
gives that `[n]` is finite locally free, i.e. the classical statement that `[n]`
is an isogeny of abelian schemes. -/
def IsogenyTheorem : Prop :=
  Flat (A.toCommGroupSchemeOver.mulByN n) ∧
    LocallyQuasiFinite (A.toCommGroupSchemeOver.mulByN n)

variable {A n}

/-- The isogeny theorem for `[n]` makes `[n]` an actual finite morphism. -/
theorem IsogenyTheorem.isFinite (h : A.IsogenyTheorem n) :
    IsFinite (A.toCommGroupSchemeOver.mulByN n) :=
  isFinite_mulByN_of_locallyQuasiFinite A n h.2

/-- The isogeny theorem for `[n]` makes `[n]` actually finite locally free. -/
theorem IsogenyTheorem.isFiniteLocallyFree (h : A.IsogenyTheorem n) :
    IsFiniteLocallyFreeMorphism (A.toCommGroupSchemeOver.mulByN n) :=
  ⟨h.isFinite, h.1, inferInstance⟩

/-- `[1]` is the identity, so the isogeny theorem holds for `n = 1` with no
input at all. -/
theorem isogenyTheorem_one (A : AbelianSchemeCore S) : A.IsogenyTheorem 1 := by
  constructor <;>
    · rw [A.toCommGroupSchemeOver.mulByN_one]
      infer_instance

/-- **The isogeny theorem propagates along products of integers**, because
`[m * n]` is the actual composite `[m] ∘ [n]`. -/
theorem IsogenyTheorem.mul {m k : ℕ} (hm : A.IsogenyTheorem m)
    (hk : A.IsogenyTheorem k) : A.IsogenyTheorem (m * k) := by
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨hk1, hk2⟩ := hk
  haveI := hm1; haveI := hm2; haveI := hk1; haveI := hk2
  constructor <;>
    · rw [A.toCommGroupSchemeOver.mulByN_mul m k]
      infer_instance

/-- **The isogeny theorem for `[p]` implies it for every power `[p^k]`**, since
`[p^k]` is the actual `k`-fold composite of `[p]`.  This is why the classical
input is only ever needed for the prime `p` itself. -/
theorem IsogenyTheorem.pow {p : ℕ} (h : A.IsogenyTheorem p) :
    ∀ k : ℕ, A.IsogenyTheorem (p ^ k)
  | 0 => by simpa using! isogenyTheorem_one A
  | (k + 1) => by
    have := (IsogenyTheorem.pow h k).mul h
    rwa [← pow_succ] at this

/-! ### Finite local freeness of the torsion schemes -/

/-- **The actual torsion scheme `A[n] ⟶ S` is finite locally free**, given the
isogeny theorem for `[n]`.

The proof is actual base-change mathematics: by construction
`A[n] = A ×_{[n], A, e} S` and its structure morphism is the actual second
projection, i.e. the base change of `[n]` along the identity section; finiteness,
flatness and local finite presentation are stable under base change in
Mathlib. -/
theorem isFiniteLocallyFreeMorphism_torsion_of_isogeny (h : A.IsogenyTheorem n) :
    IsFiniteLocallyFreeMorphism (A.torsion n).hom := by
  obtain ⟨hflat, hqf⟩ := h
  haveI := hflat
  haveI := hqf
  haveI : IsFinite (A.toCommGroupSchemeOver.mulByN n) :=
    isFinite_mulByN_of_locallyQuasiFinite A n hqf
  show IsFinite (pullback.snd (A.toCommGroupSchemeOver.mulByN n) A.one) ∧
    Flat (pullback.snd (A.toCommGroupSchemeOver.mulByN n) A.one) ∧
    LocallyOfFinitePresentation (pullback.snd (A.toCommGroupSchemeOver.mulByN n) A.one)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **The old broad finite-flat boundary is a consequence of the sharp isogeny
input.**

`AbelianSchemeTorsionFiniteFlatTheorem A p` — the statement that all the actual
torsion schemes `A[p^n]` are finite locally free over `S` — follows from the
isogeny theorem for the single morphism `[p]`.  The broad statement is therefore
no longer a boundary of the Vasiu pathway. -/
theorem torsionFiniteFlat_of_isogeny (A : AbelianSchemeCore S) {p : ℕ}
    (h : A.IsogenyTheorem p) : AbelianSchemeTorsionFiniteFlatTheorem A p :=
  fun _ n => isFiniteLocallyFreeMorphism_torsion_of_isogeny (h.pow n)

end AbelianSchemeCore

end VasiuICM
