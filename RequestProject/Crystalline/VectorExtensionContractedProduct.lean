import RequestProject.Crystalline.LocallyFreeVectorExtensionClassification

/-!
# The contracted product `E ×^K V`: torsor difference and the `V`-valued cocycle

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I: the pushout `φ_*X` of an extension
  `0 → K → E → A → 0` of commutative group schemes along a homomorphism
  `φ : K → V` of vector groups; classically the *contracted product*
  `E ×^K V = (E ×_S V)/K` for the antidiagonal action
  `k · (e, v) = (e + i(k), v - φ(k))`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I: `E → A` is an fppf torsor under the kernel `K`.

## What this file contains (round M-CRYS 6E, steps 4 and 5)

This module supplies the *torsor-theoretic input* of the contracted-product
construction, over the actual source category of round 6D
(`RequestProject/Crystalline/LocallyFreeVectorExtensionClassification.lean`),
using only actual group-scheme operations:

1. `VectorExtensionByGroup.inclK` — the inclusion `K → E` of the identified
   kernel, with its (proved) kernel universal property
   `VectorExtensionByGroup.existsUnique_liftKer` and the resulting monomorphy.
2. `VectorExtensionByGroup.torsorDiff` — the **torsor difference**: for two
   points `a, b : Z ⟶ E` with the same image in `A`, the unique
   `k : Z ⟶ K` with `b = a · i(k)`.  This is the functor-of-points form of the
   classical comparison `E ×_A E ≃ K ×_S E`; the scheme-level statement is
   `VectorExtensionByGroup.torsorDiff_pullback_comp_inclK` together with
   `torsorDiff_add`, which is exactly the cocycle additivity on
   `E ×_A E ×_A E`.
3. `VectorExtensionByGroup.cocycleV` — the **`V`-valued descent cocycle**
   `φ ∘ (torsor difference)`, with the cocycle identity `cocycleV_add` proved
   from `torsorDiff_add` and the fact that `φ` is a homomorphism (nothing is
   assumed).

Everything here is unconditional: no descent input, no freeness input, no
quotient input.  The remaining step of the contracted-product construction
(effectivity of the descent datum, i.e. the existence of the quotient scheme)
is *not* used or assumed in this file; see
`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}

namespace VectorExtensionByGroup

/-! ## 1. The identified kernel inclusion `K → E` -/

/-- **The inclusion of the identified kernel** `i : K → E` of a vector
extension `X` of `A` by the locally free vector group `K` (Mazur–Messing I: the
map `i` in `0 → K → E → A → 0`).  It is the kernel inclusion of the underlying
Messing extension, read through the actual identification `X.kerIso` of that
kernel with `K`. -/
def inclK (X : VectorExtensionByGroup A K) : K.toGroup.overObj ⟶ X.E.overObj :=
  X.kerIso.symm.overHom ≫ X.incl

instance inclK_isMonHom (X : VectorExtensionByGroup A K) : IsMonHom X.inclK :=
  inferInstanceAs (IsMonHom (X.kerIso.symm.overHom ≫ X.incl))

/-- The composite `K → E → A` is trivial: the source-facing form of
`incl ≫ proj = 1`. -/
@[simp] theorem inclK_comp_proj (X : VectorExtensionByGroup A K) :
    X.inclK ≫ X.proj = 1 := by
  rw [inclK, Category.assoc, X.toMessingVectorExtension.comp_trivial, MonObj.comp_one]

/-- **The kernel universal property in the source-facing form**: every point of
`E` killed by the projection to `A` factors uniquely through `K`. -/
theorem existsUnique_liftKer (X : VectorExtensionByGroup A K) {Z : Over S}
    (h : Z ⟶ X.E.overObj) (hh : h ≫ X.proj = 1) :
    ∃! g : Z ⟶ K.toGroup.overObj, g ≫ X.inclK = h := by
  obtain ⟨g, hg, hg'⟩ := X.toMessingVectorExtension.incl_isKernel h hh
  refine ⟨g ≫ X.kerIso.overHom, ?_, ?_⟩
  · show (g ≫ X.kerIso.overHom) ≫ X.inclK = h
    rw [inclK, Category.assoc, ← Category.assoc X.kerIso.overHom]
    have : X.kerIso.overHom ≫ X.kerIso.symm.overHom = 𝟙 _ := by
      apply Over.OverMorphism.ext
      show X.kerIso.toHom ≫ inv X.kerIso.toHom = 𝟙 _
      simp
    rw [this, Category.id_comp, hg]
  · intro y hy
    have hy' : (y ≫ X.kerIso.symm.overHom) ≫ X.incl = h := by
      rw [Category.assoc]; exact hy
    rw [← hg' _ hy', Category.assoc]
    have : X.kerIso.symm.overHom ≫ X.kerIso.overHom = 𝟙 _ := by
      apply Over.OverMorphism.ext
      show inv X.kerIso.toHom ≫ X.kerIso.toHom = 𝟙 _
      simp
    rw [this, Category.comp_id]

/-- **The kernel inclusion is a monomorphism** (proved from the uniqueness half
of the kernel universal property). -/
instance inclK_mono (X : VectorExtensionByGroup A K) : Mono X.inclK := by
  constructor
  intro Z g₁ g₂ hg
  have hh : (g₂ ≫ X.inclK) ≫ X.proj = 1 := by
    rw [Category.assoc, inclK_comp_proj, MonObj.comp_one]
  exact (X.existsUnique_liftKer (g₂ ≫ X.inclK) hh).unique hg rfl

/-! ## 2. The torsor difference of two points of `E` -/

section TorsorDiff

variable (X : VectorExtensionByGroup A K) {Z : Over S}

/-- The point `a⁻¹ · b` of `E` is killed by the projection when `a` and `b`
have the same image in `A`. -/
theorem div_comp_proj_eq_one {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    (a⁻¹ * b) ≫ X.proj = 1 := by
  rw [MonObj.mul_comp, GrpObj.inv_comp, h, inv_mul_cancel]

/-- **The torsor difference** of two points `a b : Z ⟶ E` of `E` lying over the
same point of `A`: the unique `k : Z ⟶ K` with `b = a · i(k)`.

This is the functor-of-points form of the classical torsor comparison
`E ×_A E ≃ K ×_S E` for the fppf `K`-torsor `E → A` given by an extension
(Mazur–Messing I; Messing LNM 264 Ch. I).  It is built from the *actual*
group-scheme operations and the *actual* kernel universal property. -/
def torsorDiff {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    Z ⟶ K.toGroup.overObj :=
  (X.existsUnique_liftKer (a⁻¹ * b) (X.div_comp_proj_eq_one h)).choose

@[simp] theorem torsorDiff_comp_inclK {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    X.torsorDiff h ≫ X.inclK = a⁻¹ * b :=
  (X.existsUnique_liftKer (a⁻¹ * b) (X.div_comp_proj_eq_one h)).choose_spec.1

/-- The defining property of the torsor difference in its multiplicative form:
`b = a · i(k)`. -/
theorem mul_torsorDiff_comp_inclK {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    a * (X.torsorDiff h ≫ X.inclK) = b := by
  rw [torsorDiff_comp_inclK, mul_inv_cancel_left]

/-- **Uniqueness of the torsor difference.** -/
theorem torsorDiff_unique {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj)
    (k : Z ⟶ K.toGroup.overObj) (hk : a * (k ≫ X.inclK) = b) : k = X.torsorDiff h := by
  refine (X.existsUnique_liftKer (a⁻¹ * b) (X.div_comp_proj_eq_one h)).unique ?_
    (X.torsorDiff_comp_inclK h)
  rw [← hk, inv_mul_cancel_left]

/-- The torsor difference of a point with itself is trivial. -/
@[simp] theorem torsorDiff_self (a : Z ⟶ X.E.overObj) :
    X.torsorDiff (a := a) (b := a) rfl = 1 :=
  (X.torsorDiff_unique rfl 1 (by rw [MonObj.one_comp, mul_one])).symm

/-- **Additivity of the torsor difference** — the cocycle identity on
`E ×_A E ×_A E`, proved from the group law and the monomorphy of `i`, with no
assumption. -/
theorem torsorDiff_add {a b c : Z ⟶ X.E.overObj} (hab : a ≫ X.proj = b ≫ X.proj)
    (hbc : b ≫ X.proj = c ≫ X.proj) :
    X.torsorDiff hab * X.torsorDiff hbc = X.torsorDiff (hab.trans hbc) := by
  refine X.torsorDiff_unique (hab.trans hbc) _ ?_
  rw [MonObj.mul_comp, ← mul_assoc, X.mul_torsorDiff_comp_inclK hab,
    X.mul_torsorDiff_comp_inclK hbc]

/-- The torsor difference of `a` and a translate `a · i(k)` is `k`. -/
@[simp] theorem torsorDiff_translate (a : Z ⟶ X.E.overObj) (k : Z ⟶ K.toGroup.overObj) :
    X.torsorDiff (a := a) (b := a * (k ≫ X.inclK))
      (by rw [MonObj.mul_comp, Category.assoc, inclK_comp_proj, MonObj.comp_one, mul_one]) = k :=
  (X.torsorDiff_unique _ k rfl).symm

/-- **Naturality of the torsor difference** in the test object: it is a map of
functors of points, hence an actual morphism of schemes on the fibre product
`E ×_A E`. -/
theorem torsorDiff_naturality {Z' : Over S} (w : Z' ⟶ Z) {a b : Z ⟶ X.E.overObj}
    (h : a ≫ X.proj = b ≫ X.proj) :
    w ≫ X.torsorDiff h
      = X.torsorDiff (a := w ≫ a) (b := w ≫ b)
          (by rw [Category.assoc, Category.assoc, h]) := by
  refine X.torsorDiff_unique _ _ ?_
  rw [Category.assoc, torsorDiff_comp_inclK, MonObj.comp_mul, GrpObj.comp_inv,
    mul_inv_cancel_left]

end TorsorDiff

/-! ## 3. The torsor difference on the actual fibre product `E ×_A E`

Specialising the functor-of-points construction to the universal test object
`Z = E ×_A E` produces the actual scheme morphism `E ×_A E ⟶ K`; the classical
comparison `E ×_A E ≃ K ×_S E` is `torsorDiffPullback` paired with the second
projection, and its inverse is `(k, e) ↦ (e, e · i(k))`. -/

section Pullback

variable (X : VectorExtensionByGroup A K)

/-- The actual fibre product `E ×_A E` in `Over S`. -/
abbrev sqOverA (X : VectorExtensionByGroup A K) : Over S := Limits.pullback X.proj X.proj

/-- **The torsor-difference morphism `E ×_A E ⟶ K`** (Messing LNM 264 Ch. I:
the comparison of the `K`-torsor `E → A` with the trivial one), as an actual
morphism of the actual fibre product. -/
def torsorDiffPullback : X.sqOverA ⟶ K.toGroup.overObj :=
  X.torsorDiff (a := pullback.fst X.proj X.proj) (b := pullback.snd X.proj X.proj)
    pullback.condition

@[simp] theorem torsorDiffPullback_comp_inclK :
    X.torsorDiffPullback ≫ X.inclK
      = (pullback.fst X.proj X.proj)⁻¹ * pullback.snd X.proj X.proj :=
  X.torsorDiff_comp_inclK _

/-- The universal property of `torsorDiffPullback`: on any test object, it
computes the torsor difference. -/
theorem comp_torsorDiffPullback {Z : Over S} {a b : Z ⟶ X.E.overObj}
    (h : a ≫ X.proj = b ≫ X.proj) :
    pullback.lift a b h ≫ X.torsorDiffPullback = X.torsorDiff h := by
  rw [torsorDiffPullback, X.torsorDiff_naturality (pullback.lift a b h) pullback.condition]
  congr 1 <;> simp

/-- **The classical torsor comparison `K ×_S E ⟶ E ×_A E`**, `(k, e) ↦ (e, e · i(k))`,
as an actual morphism of actual fibre products. -/
def torsorCompare : K.toGroup.overObj ⊗ X.E.overObj ⟶ X.sqOverA :=
  pullback.lift (snd _ _) ((snd _ _) * (fst _ _ ≫ X.inclK))
    (by rw [MonObj.mul_comp, Category.assoc, inclK_comp_proj, MonObj.comp_one, mul_one])

/-- The inverse comparison `E ×_A E ⟶ K ×_S E`, `(e₁, e₂) ↦ (e₂ - e₁, e₁)`, built
from the torsor difference. -/
def torsorCompareInv : X.sqOverA ⟶ K.toGroup.overObj ⊗ X.E.overObj :=
  lift X.torsorDiffPullback (pullback.fst X.proj X.proj)

@[simp] theorem torsorCompare_comp_fst :
    X.torsorCompare ≫ pullback.fst X.proj X.proj = snd _ _ :=
  pullback.lift_fst _ _ _

@[simp] theorem torsorCompare_comp_snd :
    X.torsorCompare ≫ pullback.snd X.proj X.proj
      = (snd _ _) * (fst _ _ ≫ X.inclK) :=
  pullback.lift_snd _ _ _

/-- **`E ×_A E ≃ K ×_S E`** (proved): the extension `X` exhibits `E → A` as an actual
`K`-torsor.  This is step 4 of the contracted-product construction, established with
actual group-scheme operations and the actual kernel universal property, not assumed. -/
theorem isIso_torsorCompare : IsIso X.torsorCompare := by
  refine ⟨X.torsorCompareInv, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, torsorCompareInv, lift_fst, Category.id_comp, torsorDiffPullback,
        X.torsorDiff_naturality X.torsorCompare pullback.condition]
      refine (X.torsorDiff_unique _ (fst _ _) ?_).symm
      rw [torsorCompare_comp_fst, torsorCompare_comp_snd]
    · rw [Category.assoc, torsorCompareInv, lift_snd, torsorCompare_comp_fst, Category.id_comp]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, torsorCompare_comp_fst, torsorCompareInv, lift_snd, Category.id_comp]
    · rw [Category.assoc, torsorCompare_comp_snd, Category.id_comp, MonObj.comp_mul,
        torsorCompareInv, lift_snd, ← Category.assoc, lift_fst,
        torsorDiffPullback_comp_inclK, mul_inv_cancel_left]

end Pullback

/-! ## 4. The `V`-valued descent cocycle -/

section Cocycle

variable (X : VectorExtensionByGroup A K) (φ : LocallyFreeVectorGroupHom K V)

/-- **The `V`-valued cocycle** attached to the extension `X` and the linear map
`φ : K → V`: the transition datum of the trivial `V`-torsor `E ×_S V` over the
cover `E → A`, given at the level of points by `φ` applied to the torsor
difference (Mazur–Messing I: the cocycle defining the contracted product
`E ×^K V`). -/
def cocycleV {Z : Over S} {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    Z ⟶ V.toGroup.overObj :=
  X.torsorDiff h ≫ φ.overHom

/-- **The cocycle identity** on `E ×_A E ×_A E`, proved from additivity of the
torsor difference and the fact that `φ` is a homomorphism of group schemes.  It
is not assumed anywhere. -/
theorem cocycleV_add {Z : Over S} {a b c : Z ⟶ X.E.overObj}
    (hab : a ≫ X.proj = b ≫ X.proj) (hbc : b ≫ X.proj = c ≫ X.proj) :
    X.cocycleV φ hab * X.cocycleV φ hbc = X.cocycleV φ (hab.trans hbc) := by
  rw [cocycleV, cocycleV, cocycleV, ← MonObj.mul_comp, torsorDiff_add]

/-- The cocycle is trivial on the diagonal. -/
@[simp] theorem cocycleV_self {Z : Over S} (a : Z ⟶ X.E.overObj) :
    X.cocycleV φ (a := a) (b := a) rfl = 1 := by
  rw [cocycleV, torsorDiff_self, MonObj.one_comp]

/-- Antisymmetry of the cocycle. -/
theorem cocycleV_symm {Z : Over S} {a b : Z ⟶ X.E.overObj} (h : a ≫ X.proj = b ≫ X.proj) :
    X.cocycleV φ h.symm = (X.cocycleV φ h)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, mul_comm, cocycleV_add, cocycleV_self]

/-- **The cocycle as an actual morphism of schemes** on the actual fibre
product `E ×_A E`: the descent datum of the trivial `V`-torsor `E ×_S V`
transported by `φ`. -/
def cocycleVPullback : X.sqOverA ⟶ V.toGroup.overObj :=
  X.torsorDiffPullback ≫ φ.overHom

theorem cocycleVPullback_eq :
    X.cocycleVPullback φ
      = X.cocycleV φ (a := pullback.fst X.proj X.proj) (b := pullback.snd X.proj X.proj)
          pullback.condition := rfl

end Cocycle

/-! ## 5. The antidiagonal `K`-action on the prequotient `E ×_S V`

The contracted product is the quotient of the *actual* prequotient `E ×_S V` by
the actual antidiagonal action `k · (e, v) = (e + i(k), v - φ(k))` (Mazur–Messing
I).  The prequotient is the product in `Over S`, i.e. the actual fibre product
`E ×_S V`; no object of the form `E ×_A V` is used. -/

section Action

variable (X : VectorExtensionByGroup A K) (φ : LocallyFreeVectorGroupHom K V)

/-- The prequotient `E ×_S V` of the contracted product. -/
abbrev prequotient (X : VectorExtensionByGroup A K) (V : LocallyFreeVectorGroup S) :
    Over S := X.E.overObj ⊗ V.toGroup.overObj

/-- **The antidiagonal action on points**: `k · (e, v) = (e + i(k), v - φ(k))`. -/
def actPt {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V) :
    Z ⟶ X.prequotient V :=
  lift (p ≫ fst _ _ * k ≫ X.inclK) (p ≫ snd _ _ * (k ≫ φ.overHom)⁻¹)

@[simp] theorem actPt_comp_fst {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ fst _ _ = p ≫ fst _ _ * k ≫ X.inclK := lift_fst _ _

@[simp] theorem actPt_comp_snd {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ snd _ _ = p ≫ snd _ _ * (k ≫ φ.overHom)⁻¹ := lift_snd _ _

/-- The action of the neutral element is trivial. -/
@[simp] theorem actPt_one {Z : Over S} (p : Z ⟶ X.prequotient V) :
    X.actPt φ (1 : Z ⟶ K.toGroup.overObj) p = p := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [actPt, MonObj.one_comp]

/-- **The action axiom** (proved): the antidiagonal action really is an action of
the group scheme `K`. -/
theorem actPt_actPt {Z : Over S} (k k' : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V) :
    X.actPt φ k (X.actPt φ k' p) = X.actPt φ (k' * k) p := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [actPt_comp_fst, actPt_comp_fst, actPt_comp_fst, MonObj.mul_comp, mul_assoc]
  · rw [actPt_comp_snd, actPt_comp_snd, actPt_comp_snd, MonObj.mul_comp, mul_inv,
      mul_assoc]

/-- **Naturality of the action** in the test object: it is induced by an actual
morphism of schemes. -/
theorem actPt_naturality {Z Z' : Over S} (w : Z' ⟶ Z) (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    w ≫ X.actPt φ k p = X.actPt φ (w ≫ k) (w ≫ p) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [actPt, Category.assoc, MonObj.comp_mul, GrpObj.comp_inv]

/-- **The antidiagonal action as an actual morphism of schemes**
`K ×_S (E ×_S V) ⟶ E ×_S V`. -/
def act : K.toGroup.overObj ⊗ X.prequotient V ⟶ X.prequotient V :=
  X.actPt φ (fst _ _) (snd _ _)

theorem comp_act {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V) :
    lift k p ≫ X.act φ = X.actPt φ k p := by
  rw [act, X.actPt_naturality φ (lift k p) (fst _ _) (snd _ _), lift_fst, lift_snd]

/-- **The action is free** (proved): a point of the prequotient is fixed only by the
neutral element.  Freeness is what makes `E ×_S V → E ×^K V` a `K`-torsor. -/
theorem actPt_eq_self_iff {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) : X.actPt φ k p = p ↔ k = 1 := by
  constructor
  · intro h
    have h1 : p ≫ fst _ _ * k ≫ X.inclK = p ≫ fst _ _ := by
      rw [← actPt_comp_fst (X := X) (φ := φ) k p, h]
    have h2 : k ≫ X.inclK = (1 : Z ⟶ K.toGroup.overObj) ≫ X.inclK := by
      rw [MonObj.one_comp]
      exact mul_left_cancel (a := p ≫ fst _ _) (by rw [h1, mul_one])
    exact (cancel_mono X.inclK).1 h2
  · rintro rfl; exact X.actPt_one φ p

/-- **The projection of the prequotient to `A` is invariant** under the antidiagonal
action: `E ×_S V → E → A` factors (fppf-locally) through the contracted product. -/
@[simp] theorem actPt_comp_projA {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ fst _ _ ≫ X.proj = p ≫ fst _ _ ≫ X.proj := by
  rw [← Category.assoc, actPt_comp_fst, MonObj.mul_comp, Category.assoc k X.inclK X.proj,
    inclK_comp_proj, MonObj.comp_one, mul_one, Category.assoc]

/-- **The action realises the `V`-valued cocycle**: two points of the prequotient
whose first components `a, b` lie over the same point of `A` are related by the
torsor difference, and the induced change of the `V`-coordinate is `φ` of it.  This
is the statement that `cocycleV` is the transition datum of the trivial `V`-torsor
`E ×_S V` over the cover `E → A`. -/
theorem actPt_torsorDiff {Z : Over S} {a b : Z ⟶ X.E.overObj}
    (h : a ≫ X.proj = b ≫ X.proj) (v : Z ⟶ V.toGroup.overObj) :
    X.actPt φ (X.torsorDiff h) (lift a v) = lift b (v * (X.cocycleV φ h)⁻¹) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [actPt_comp_fst, lift_fst, lift_fst, X.mul_torsorDiff_comp_inclK h]
  · rw [actPt_comp_snd, lift_snd, lift_snd, cocycleV]

end Action

end VectorExtensionByGroup

end Messing
end Dieudonne
end Va3

end
