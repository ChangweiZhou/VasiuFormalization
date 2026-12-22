import RequestProject.Crystalline.VectorGroupFlatCover
import RequestProject.Crystalline.VectorExtensionContractedProductDescent

/-!
# The contracted product of a *split* vector extension, constructed

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the pushout `φ_*X` of an extension
  `0 → K → E → A → 0` along a homomorphism `φ : K → V` of vector groups is the
  contracted product `E ×^K V = (E ×_S V)/K` for the antidiagonal action
  `k · (e, v) = (e + i(k), v - φ(k))`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I:
  `E → A` is an fppf torsor under the kernel `K`; the contracted product is the
  associated `V`-torsor, and it is obtained by descending the *trivial* torsor
  along the cover — over which the `K`-torsor `E → A` is split.

## What this file contains (round M-CRYS 6H)

Round 6E isolated the single geometric input of the contracted-product
construction as `Va3.Dieudonne.Messing.ContractedProductQuotient X φ`
(effectivity of fpqc descent for the one affine torsor `E ×_S V → E ×^K V`); see
`VECTOR_EXTENSION_CONTRACTED_PRODUCT_AUDIT.md`.  Everything else on that path is
already a theorem of the repository.

This file *discharges that input, unconditionally, on the split locus*: if the
`K`-torsor `E → A` admits an actual section (a splitting of the extension in the
scheme-theoretic sense), then the quotient `(E ×_S V)/K` **exists**, and it is
explicitly the actual `S`-scheme `A ×_S V` with the actual quotient morphism

```text
q : E ×_S V ⟶ A ×_S V,   q (e, v) = (proj e, v + φ (e - s (proj e))).
```

No descent input, no effectivity hypothesis, and no new axiom is used: the
quotient morphism is *constructed*, its invariance and torsor property are
*proved* from the round-6E torsor-difference API, and the fact that it is an
affine faithfully flat cover is *proved* by exhibiting the explicit trivialising
isomorphism `E ×_S V ≅ K ×_S (A ×_S V)`
(`Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isIso_chart`) together
with `RequestProject/Crystalline/VectorGroupFlatCover.lean`.

This is the local model of the general case: an extension is fppf-locally split,
so the general effectivity statement is exactly the assertion that the object
constructed here descends.  The general case remains open; see the honest scope
statement in `CONTRACTED_PRODUCT_SPLIT_REPORT.md`.

## Main declarations

* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting` — an actual section of
  the projection `E → A`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.retract` — the induced
  retraction `E → K`, `e ↦ e - s(proj e)`, with its translation rule.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.quotMap` — the actual
  quotient morphism `E ×_S V ⟶ A ×_S V`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.chart` and
  `isIso_chart` — the actual trivialisation `E ×_S V ≅ K ×_S (A ×_S V)`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.contractedProductQuotient`
  — the actual `ContractedProductQuotient X φ` of a split extension.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.inputs` — the auxiliary
  fppf data of round 6E for this quotient, reduced to the two general
  fppf-local-on-source facts (Stacks 02VL/02VM) alone.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension`,
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension.splitting`,
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.trivialExtension.contractedProductQuotient`
  — the trivial extension `A ×_S K`, its splitting, and the resulting
  unconditional contracted product; in particular the split hypothesis is
  satisfiable and the construction is not vacuous.

* `Va3.Dieudonne.Messing.ContractedProductQuotient.iso` — uniqueness: any two
  contracted-product quotients of the same prequotient are canonically
  isomorphic over the prequotient.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.Splitting.isoTrivialQuotient` —
  consequently, for a split extension *every* contracted-product quotient is
  canonically `A ×_S V`.

No `sorry`, no new axiom.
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

/-! ## 0. Two elementary commutative-group identities

The points of a commutative group scheme over a test object form a commutative
group; these are the only two group-theoretic manipulations used below. -/

/-- `a - b + (r + b) = a + r` in a commutative group. -/
theorem mul_inv_mul_cancel_aux {G : Type*} [CommGroup G] (a b r : G) :
    a * b⁻¹ * (r * b) = a * r := by
  rw [mul_comm r b, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel, mul_one]

/-- From `a + r = b + (r + c)` conclude `a - c = b`, in a commutative group. -/
theorem mul_cancel_aux {G : Type*} [CommGroup G] {a b r c : G}
    (h : a * r = b * (r * c)) : a * c⁻¹ = b := by
  have h' : a * r = b * c * r := by rw [h, mul_assoc, mul_comm r c]
  rw [mul_right_cancel h', mul_inv_cancel_right]

/-! ## 1. Splittings -/

/-- **A splitting of a vector extension** `0 → K → E → A → 0`: an actual section
of the actual projection `E → A` in `Over S`.

Only a *scheme-theoretic* section is required — it is not assumed to be a
homomorphism of group schemes.  This is exactly the datum that trivialises the
`K`-torsor `E → A` of Messing LNM 264, Ch. I. -/
structure Splitting (X : VectorExtensionByGroup A K) where
  /-- The actual section of the projection. -/
  sec : A.overObj ⟶ X.E.overObj
  /-- It really is a section. -/
  sec_comp_proj : sec ≫ X.proj = 𝟙 A.overObj

namespace Splitting

variable {X : VectorExtensionByGroup A K} (σ : X.Splitting)

/-- The point `s(proj e)` of `E` lies over the same point of `A` as `e`. -/
theorem sec_proj_comp_proj {Z : Over S} (e : Z ⟶ X.E.overObj) :
    (e ≫ X.proj ≫ σ.sec) ≫ X.proj = e ≫ X.proj := by
  rw [Category.assoc, Category.assoc, σ.sec_comp_proj, Category.comp_id]

/-- **The retraction `E → K` attached to a splitting**: at the level of points,
`e ↦ e - s(proj e)`, i.e. the torsor difference of `e` and the chosen point
`s(proj e)` of its fibre.  This is the trivialisation of the `K`-torsor
`E → A`. -/
def retract {Z : Over S} (e : Z ⟶ X.E.overObj) : Z ⟶ K.toGroup.overObj :=
  X.torsorDiff (σ.sec_proj_comp_proj e)

/-- The defining property of the retraction: `s(proj e) · i(retract e) = e`. -/
@[simp] theorem sec_mul_retract {Z : Over S} (e : Z ⟶ X.E.overObj) :
    (e ≫ X.proj ≫ σ.sec) * (σ.retract e ≫ X.inclK) = e :=
  X.mul_torsorDiff_comp_inclK _

/-- **Uniqueness of the retraction.** -/
theorem retract_unique {Z : Over S} (e : Z ⟶ X.E.overObj) (k : Z ⟶ K.toGroup.overObj)
    (hk : (e ≫ X.proj ≫ σ.sec) * (k ≫ X.inclK) = e) : k = σ.retract e :=
  X.torsorDiff_unique _ k hk

/-- **Naturality of the retraction** in the test object: it is induced by an
actual morphism of schemes. -/
theorem retract_naturality {Z Z' : Over S} (w : Z' ⟶ Z) (e : Z ⟶ X.E.overObj) :
    w ≫ σ.retract e = σ.retract (w ≫ e) := by
  refine σ.retract_unique (w ≫ e) (w ≫ σ.retract e) ?_
  conv_rhs => rw [← σ.sec_mul_retract e]
  rw [MonObj.comp_mul, Category.assoc, Category.assoc]

/-- **The retraction kills the section**: `retract (s a) = 0`. -/
@[simp] theorem retract_sec {Z : Over S} (a : Z ⟶ A.overObj) :
    σ.retract (a ≫ σ.sec) = 1 := by
  refine (σ.retract_unique (a ≫ σ.sec) 1 ?_).symm
  rw [MonObj.one_comp, mul_one, Category.assoc, ← Category.assoc σ.sec,
    σ.sec_comp_proj, Category.id_comp]

/-- **The translation rule for the retraction**: `retract (e + i k) = retract e + k`.
This is the statement that the retraction is a trivialisation of the `K`-torsor. -/
theorem retract_translate {Z : Over S} (e : Z ⟶ X.E.overObj) (k : Z ⟶ K.toGroup.overObj) :
    σ.retract (e * (k ≫ X.inclK)) = σ.retract e * k := by
  have hp : (e * (k ≫ X.inclK)) ≫ X.proj = e ≫ X.proj := by
    rw [MonObj.mul_comp, Category.assoc, inclK_comp_proj, MonObj.comp_one, mul_one]
  refine (σ.retract_unique _ _ ?_).symm
  rw [← Category.assoc, hp, Category.assoc, MonObj.mul_comp, ← mul_assoc,
    σ.sec_mul_retract e]

/-! ## 2. The quotient morphism -/

variable (φ : LocallyFreeVectorGroupHom K V)

/-- **The quotient morphism of the contracted product of a split extension**:
the actual morphism `E ×_S V ⟶ A ×_S V` given on points by
`(e, v) ↦ (proj e, v + φ(e - s(proj e)))` (Mazur–Messing I: the contracted
product of a trivialised torsor is the trivial `V`-torsor). -/
def quotMap : X.prequotient V ⟶ A.overObj ⊗ V.toGroup.overObj :=
  lift (fst _ _ ≫ X.proj) (snd _ _ * (σ.retract (fst _ _) ≫ φ.overHom))

@[simp] theorem quotMap_comp_fst :
    σ.quotMap φ ≫ fst _ _ = fst _ _ ≫ X.proj := lift_fst _ _

@[simp] theorem quotMap_comp_snd :
    σ.quotMap φ ≫ snd _ _ = snd _ _ * (σ.retract (fst _ _) ≫ φ.overHom) := lift_snd _ _

/-- The value of the quotient morphism on an arbitrary point of the
prequotient. -/
theorem comp_quotMap {Z : Over S} (p : Z ⟶ X.prequotient V) :
    p ≫ σ.quotMap φ
      = lift ((p ≫ fst _ _) ≫ X.proj)
          ((p ≫ snd _ _) * (σ.retract (p ≫ fst _ _) ≫ φ.overHom)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, quotMap_comp_fst, lift_fst, Category.assoc]
  · rw [Category.assoc, quotMap_comp_snd, lift_snd, MonObj.comp_mul, ← Category.assoc,
      σ.retract_naturality]

/-- **The quotient morphism is invariant under the antidiagonal action** (proved). -/
theorem actPt_comp_quotMap {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ σ.quotMap φ = p ≫ σ.quotMap φ := by
  rw [σ.comp_quotMap φ, σ.comp_quotMap φ, actPt_comp_fst, actPt_comp_snd]
  rw [show (p ≫ fst _ _ * k ≫ X.inclK) ≫ X.proj = (p ≫ fst _ _) ≫ X.proj from by
    rw [MonObj.mul_comp, Category.assoc k X.inclK X.proj, inclK_comp_proj,
      MonObj.comp_one, mul_one]]
  rw [σ.retract_translate, MonObj.mul_comp, mul_inv_mul_cancel_aux]

/-- **The torsor property of the quotient morphism** (proved): two points of the
prequotient with the same image are related by the antidiagonal action. -/
theorem exists_translation_quotMap {Z : Over S} (p₁ p₂ : Z ⟶ X.prequotient V)
    (h : p₁ ≫ σ.quotMap φ = p₂ ≫ σ.quotMap φ) :
    ∃ k : Z ⟶ K.toGroup.overObj, X.actPt φ k p₁ = p₂ := by
  rw [σ.comp_quotMap φ, σ.comp_quotMap φ] at h
  have hfst : (p₁ ≫ fst _ _) ≫ X.proj = (p₂ ≫ fst _ _) ≫ X.proj := by
    have := congrArg (· ≫ fst _ _) h
    simpa using! this
  have hsnd : (p₁ ≫ snd _ _) * (σ.retract (p₁ ≫ fst _ _) ≫ φ.overHom)
      = (p₂ ≫ snd _ _) * (σ.retract (p₂ ≫ fst _ _) ≫ φ.overHom) := by
    have := congrArg (· ≫ snd _ _) h
    simpa using! this
  refine ⟨X.torsorDiff hfst, ?_⟩
  set k := X.torsorDiff hfst with hk
  have he : (p₁ ≫ fst _ _) * (k ≫ X.inclK) = p₂ ≫ fst _ _ :=
    X.mul_torsorDiff_comp_inclK hfst
  have hret : σ.retract (p₂ ≫ fst _ _) = σ.retract (p₁ ≫ fst _ _) * k := by
    rw [← he, σ.retract_translate]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [actPt_comp_fst, he]
  · rw [actPt_comp_snd]
    have hR : σ.retract (p₂ ≫ fst _ _) ≫ φ.overHom
        = (σ.retract (p₁ ≫ fst _ _) ≫ φ.overHom) * (k ≫ φ.overHom) := by
      rw [hret, MonObj.mul_comp]
    rw [hR] at hsnd
    exact mul_cancel_aux hsnd

/-! ## 3. The trivialisation `E ×_S V ≅ K ×_S (A ×_S V)` -/

/-- **The trivialising chart** `E ×_S V ⟶ K ×_S (A ×_S V)`,
`(e, v) ↦ (e - s(proj e), q(e, v))`.  Its second component is the quotient
morphism itself, which is what identifies `q` with the projection of a trivial
`K`-bundle. -/
def chart : X.prequotient V ⟶ K.toGroup.overObj ⊗ (A.overObj ⊗ V.toGroup.overObj) :=
  lift (σ.retract (fst _ _)) (σ.quotMap φ)

@[simp] theorem chart_comp_fst : σ.chart φ ≫ fst _ _ = σ.retract (fst _ _) := lift_fst _ _

@[simp] theorem chart_comp_snd : σ.chart φ ≫ snd _ _ = σ.quotMap φ := lift_snd _ _

/-- **The inverse chart** `K ×_S (A ×_S V) ⟶ E ×_S V`,
`(k, (a, v)) ↦ (s(a) + i(k), v - φ(k))`. -/
def chartInv : K.toGroup.overObj ⊗ (A.overObj ⊗ V.toGroup.overObj) ⟶ X.prequotient V :=
  lift ((snd _ _ ≫ fst _ _ ≫ σ.sec) * (fst _ _ ≫ X.inclK))
    ((snd _ _ ≫ snd _ _) * (fst _ _ ≫ φ.overHom)⁻¹)

@[simp] theorem chartInv_comp_fst :
    σ.chartInv φ ≫ fst _ _ = (snd _ _ ≫ fst _ _ ≫ σ.sec) * (fst _ _ ≫ X.inclK) :=
  lift_fst _ _

@[simp] theorem chartInv_comp_snd :
    σ.chartInv φ ≫ snd _ _ = (snd _ _ ≫ snd _ _) * (fst _ _ ≫ φ.overHom)⁻¹ :=
  lift_snd _ _

/-- The retraction of the first component of the inverse chart is the `K`-coordinate:
the inverse chart really is a trivialisation of the `K`-torsor. -/
theorem retract_chartInv :
    σ.retract (σ.chartInv φ ≫ fst _ _)
      = (fst _ _ : K.toGroup.overObj ⊗ (A.overObj ⊗ V.toGroup.overObj)
          ⟶ K.toGroup.overObj) := by
  rw [chartInv_comp_fst, σ.retract_translate, ← Category.assoc, σ.retract_sec, one_mul]

/-- The inverse chart is a section of the quotient morphism, up to the projection:
`chartInv ≫ q` is the projection `K ×_S (A ×_S V) ⟶ A ×_S V`. -/
theorem chartInv_comp_quotMap : σ.chartInv φ ≫ σ.quotMap φ = snd _ _ := by
  rw [σ.comp_quotMap φ]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, chartInv_comp_fst, MonObj.mul_comp, Category.assoc (fst _ _) X.inclK X.proj,
      inclK_comp_proj, MonObj.comp_one, mul_one,
      Category.assoc (snd _ _) (fst _ _ ≫ σ.sec) X.proj,
      Category.assoc (fst _ _) σ.sec X.proj, σ.sec_comp_proj, Category.comp_id]
  · rw [lift_snd, chartInv_comp_snd, retract_chartInv, inv_mul_cancel_right]

/-- The chart followed by the inverse chart is the identity. -/
theorem chart_comp_chartInv : σ.chart φ ≫ σ.chartInv φ = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, chartInv_comp_fst, MonObj.comp_mul,
      ← Category.assoc (σ.chart φ) (snd _ _) (fst _ _ ≫ σ.sec), chart_comp_snd,
      ← Category.assoc (σ.quotMap φ) (fst _ _) σ.sec, quotMap_comp_fst,
      ← Category.assoc (σ.chart φ) (fst _ _) X.inclK, chart_comp_fst,
      Category.assoc (fst _ _) X.proj σ.sec, Category.id_comp]
    exact σ.sec_mul_retract _
  · rw [Category.assoc, chartInv_comp_snd, MonObj.comp_mul, GrpObj.comp_inv,
      ← Category.assoc (σ.chart φ) (snd _ _) (snd _ _), chart_comp_snd, quotMap_comp_snd,
      ← Category.assoc (σ.chart φ) (fst _ _) φ.overHom, chart_comp_fst,
      Category.id_comp, mul_inv_cancel_right]

/-- The inverse chart followed by the chart is the identity. -/
theorem chartInv_comp_chart : σ.chartInv φ ≫ σ.chart φ = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, chart_comp_fst, σ.retract_naturality, retract_chartInv,
      Category.id_comp]
  · rw [Category.assoc, chart_comp_snd, chartInv_comp_quotMap, Category.id_comp]

/-- **The chart is an actual isomorphism** (proved): a split extension trivialises
the prequotient, `E ×_S V ≅ K ×_S (A ×_S V)`, compatibly with the quotient
morphism. -/
theorem isIso_chart : IsIso (σ.chart φ) :=
  ⟨σ.chartInv φ, σ.chart_comp_chartInv φ, σ.chartInv_comp_chart φ⟩

/-- **The quotient morphism is an actual affine faithfully flat cover** (proved):
it is the projection of a trivial `K`-bundle read through the chart, and a
locally free vector group is affine, flat and faithfully flat over the base. -/
theorem isOverCover_quotMap : IsOverCover (σ.quotMap φ) := by
  haveI := σ.isIso_chart φ
  rw [← chart_comp_snd σ φ]
  exact (isOverCover_of_isIso (σ.chart φ)).comp (K.isOverCover_snd _)

/-- The quotient morphism is locally of finite presentation, so the cover is
fppf and not merely fpqc. -/
theorem locallyOfFinitePresentation_quotMap :
    LocallyOfFinitePresentation (σ.quotMap φ).left := by
  haveI := σ.isIso_chart φ
  haveI : IsIso (σ.chart φ).left :=
    ⟨(inv (σ.chart φ)).left, by rw [← Over.comp_left, IsIso.hom_inv_id, Over.id_left],
      by rw [← Over.comp_left, IsIso.inv_hom_id, Over.id_left]⟩
  rw [← chart_comp_snd σ φ, Over.comp_left]
  exact MorphismProperty.comp_mem _ _ _ inferInstance (K.locallyOfFinitePresentation_snd _)

/-! ## 4. The contracted-product quotient of a split extension -/

/-- **The contracted-product quotient of a split vector extension, constructed.**

This discharges — unconditionally, with no effectivity hypothesis — the isolated
geometric input `Va3.Dieudonne.Messing.ContractedProductQuotient` of round 6E for
every extension admitting a section: the quotient of the prequotient `E ×_S V`
by the antidiagonal `K`-action exists, and it is the actual scheme `A ×_S V`.
(Mazur–Messing I: for a trivialised `K`-torsor the contracted product `E ×^K V`
is the trivial `V`-torsor over `A`.) -/
def contractedProductQuotient : ContractedProductQuotient X φ where
  Q := A.overObj ⊗ V.toGroup.overObj
  q := σ.quotMap φ
  isCover := σ.isOverCover_quotMap φ
  invariant := fun k p => σ.actPt_comp_quotMap φ k p
  exists_translation := fun p₁ p₂ h => σ.exists_translation_quotMap φ p₁ p₂ h

@[simp] theorem contractedProductQuotient_Q :
    (σ.contractedProductQuotient φ).Q = A.overObj ⊗ V.toGroup.overObj := rfl

@[simp] theorem contractedProductQuotient_q :
    (σ.contractedProductQuotient φ).q = σ.quotMap φ := rfl

/-- **The descended projection of the split contracted product is the first
projection** `A ×_S V → A`.

The projection `E ×^K V → A` of round 6E is *descended* from `(e, v) ↦ proj e`
along the quotient morphism; for a split extension the quotient is the actual
scheme `A ×_S V` and the quotient morphism already satisfies
`q ≫ fst = fst ≫ proj`, so the descended projection is the actual first
projection (Mazur–Messing I: the contracted product of a trivialised torsor is
the trivial `V`-torsor `A ×_S V → A`). -/
theorem projQ_eq :
    (σ.contractedProductQuotient φ).projQ = fst A.overObj V.toGroup.overObj := by
  refine (σ.isOverCover_quotMap φ).eq_of_comp_eq ?_
  show (σ.contractedProductQuotient φ).q ≫ _ = _
  rw [ContractedProductQuotient.q_comp_projQ]
  exact (σ.quotMap_comp_fst φ).symm

/-- **The auxiliary fppf data of round 6E for the split contracted product,
unconditionally.**

By `projQ_eq` the descended projection of the split contracted product is the
first projection of `A ×_S V`, which is the base change of `V → S` along
`A → S`; flatness and local finite presentation of a locally free vector group
therefore give both fields directly.  In particular **neither** of the two
general fppf-local-on-source descent facts (Stacks 02VL for flatness, 02VM for
local finite presentation) is needed on the split locus: they were only ever used
to transport these two properties across the quotient morphism, and here the
quotient morphism is known explicitly. -/
theorem inputs : (σ.contractedProductQuotient φ).Inputs where
  proj_flat := by
    rw [σ.projQ_eq φ]
    exact MorphismProperty.pullback_fst (P := @Flat) _ _ V.flat_hom
  proj_lfp := by
    rw [σ.projQ_eq φ]
    exact MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation) _ _
      V.locallyOfFinitePresentation_hom

end Splitting

/-! ## 5. The trivial extension, and non-vacuity of the split case -/

section Trivial

variable (A K)

/-- The trivial homomorphism `K → A` is a homomorphism of group objects. -/
instance isMonHom_one_toBase : IsMonHom (1 : K.toGroup.overObj ⟶ A.overObj) :=
  inferInstanceAs (IsMonHom (toUnit _ ≫ η[A.overObj]))

/-- **The trivial vector extension** `0 → K → A ×_S K → A → 0` (Mazur–Messing I:
the zero class of `Ext(A, K)`), with total space the actual product group scheme,
projection the actual first projection and kernel inclusion the actual second
coprojection. -/
def trivialExtension : VectorExtensionByGroup A K where
  toMessingVectorExtension :=
    { E := A.prod K.toGroup
      ker := K.toGroup
      ker_vec := K.isVectorGroupLocally
      incl := lift 1 (𝟙 K.toGroup.overObj)
      incl_isMonHom := inferInstance
      proj := fst A.overObj K.toGroup.overObj
      proj_isMonHom := inferInstance
      comp_trivial := lift_fst _ _
      proj_epi := by
        refine ⟨fun {T} f₁ f₂ h => ?_⟩
        have hsplit : lift (𝟙 A.overObj) 1 ≫ fst A.overObj K.toGroup.overObj
            = 𝟙 _ := lift_fst _ _
        calc f₁ = (lift (𝟙 A.overObj) 1 ≫ fst A.overObj K.toGroup.overObj) ≫ f₁ := by
              rw [hsplit, Category.id_comp]
          _ = lift (𝟙 A.overObj) 1 ≫ (fst A.overObj K.toGroup.overObj ≫ f₁) := by
              rw [Category.assoc]
          _ = lift (𝟙 A.overObj) 1 ≫ (fst A.overObj K.toGroup.overObj ≫ f₂) := by rw [h]
          _ = (lift (𝟙 A.overObj) 1 ≫ fst A.overObj K.toGroup.overObj) ≫ f₂ := by
              rw [Category.assoc]
          _ = f₂ := by rw [hsplit, Category.id_comp]
      incl_isKernel := by
        intro Z h hh
        refine ⟨h ≫ snd _ _, ?_, ?_⟩
        · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, lift_fst, hh, MonObj.comp_one]
          · rw [Category.assoc, lift_snd, Category.comp_id]
        · intro g hg
          rw [← hg, Category.assoc, lift_snd, Category.comp_id]
      proj_flat :=
        MorphismProperty.pullback_fst (P := @Flat) A.hom K.toGroup.hom K.flat_hom
      proj_surjective :=
        MorphismProperty.pullback_fst (P := @Surjective) A.hom K.toGroup.hom K.surjective_hom
      proj_locallyOfFinitePresentation :=
        MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation) A.hom K.toGroup.hom
          K.locallyOfFinitePresentation_hom }
  kerIso := GroupSchemeIsoOver.refl _

/-- **The trivial extension is split** by the actual first coprojection
`a ↦ (a, 0)`.  In particular the hypotheses of §4 are satisfiable, and the
contracted product of the trivial extension along any `φ : K → V` exists. -/
def trivialExtension.splitting : (trivialExtension A K).Splitting where
  sec := lift (𝟙 A.overObj) 1
  sec_comp_proj := lift_fst _ _

/-- The contracted product of the trivial extension along `φ` exists, with no
hypothesis whatsoever. -/
def trivialExtension.contractedProductQuotient (φ : LocallyFreeVectorGroupHom K V) :
    ContractedProductQuotient (trivialExtension A K) φ :=
  (trivialExtension.splitting A K).contractedProductQuotient φ

end Trivial

end VectorExtensionByGroup

/-! ## 6. Uniqueness of the contracted-product quotient

The quotient produced in §4 is *the* contracted product: any two quotients of the
same prequotient by the same action are canonically isomorphic over the
prequotient.  This is what makes the split construction a computation of the
contracted product rather than one more candidate for it. -/

namespace ContractedProductQuotient

variable {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
variable {X : VectorExtensionByGroup A K} {φ : LocallyFreeVectorGroupHom K V}

/-- **The canonical comparison morphism** between two contracted-product
quotients of the same prequotient: the descent of the second quotient morphism
through the first. -/
def compare (D D' : ContractedProductQuotient X φ) : D.Q ⟶ D'.Q :=
  D.descendHom D'.q fun k p => D'.invariant k p

@[simp] theorem q_comp_compare (D D' : ContractedProductQuotient X φ) :
    D.q ≫ compare D D' = D'.q :=
  D.comp_descendHom _ _

/-- The two comparison morphisms are mutually inverse. -/
theorem compare_comp_compare (D D' : ContractedProductQuotient X φ) :
    compare D D' ≫ compare D' D = 𝟙 D.Q := by
  refine D.isCover.eq_of_comp_eq ?_
  rw [← Category.assoc, q_comp_compare, q_comp_compare, Category.comp_id]

instance isIso_compare (D D' : ContractedProductQuotient X φ) : IsIso (compare D D') :=
  ⟨compare D' D, compare_comp_compare D D', compare_comp_compare D' D⟩

/-- **The contracted-product quotient is unique up to a canonical isomorphism**
compatible with the quotient morphisms. -/
def iso (D D' : ContractedProductQuotient X φ) : D.Q ≅ D'.Q :=
  asIso (compare D D')

end ContractedProductQuotient

namespace VectorExtensionByGroup

variable {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}
variable {X : VectorExtensionByGroup A K}

/-- **For a split extension every contracted-product quotient is `A ×_S V`.**

Combining §4 with the uniqueness of §6: whatever quotient one is handed, it is
canonically isomorphic to the actual fibre product `A ×_S V`, compatibly with
the quotient morphisms (Mazur–Messing I: the pushout of a split extension is
split). -/
def Splitting.isoTrivialQuotient (σ : X.Splitting) (φ : LocallyFreeVectorGroupHom K V)
    (D : ContractedProductQuotient X φ) : D.Q ≅ A.overObj ⊗ V.toGroup.overObj :=
  ContractedProductQuotient.iso D (σ.contractedProductQuotient φ)

end VectorExtensionByGroup

end Messing
end Dieudonne
end Va3

end
