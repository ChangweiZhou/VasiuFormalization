import RequestProject.Crystalline.VectorExtensionContractedProduct
import RequestProject.Crystalline.OverSchemeDescent

/-!
# Descending the contracted product `E ×^K V` to an actual scheme

Informal source reference: B. Mazur and W. Messing, *Universal extensions and one
dimensional crystalline cohomology*, LNM 370, Ch. I — the pushout of the extension
`0 → K → E → A → 0` along `φ : K → V` is the contracted product
`E ×^K V = (E ×_S V)/K` for the antidiagonal action
`k · (e, v) = (e + i(k), v − φ(k))`.

## The one geometric input, and what is proved from it

`RequestProject/Crystalline/VectorExtensionContractedProduct.lean` constructs, with
no hypotheses, the actual prequotient `E ×_S V`, the actual antidiagonal action, the
actual torsor difference `E ×_A E ≃ K ×_S E` and the actual `V`-valued cocycle.  What
is *not* available in the pinned Mathlib is the effectivity of fpqc descent for
schemes: there is no theorem producing the quotient scheme of a free action, nor the
descent of a quasi-coherent algebra along an fpqc cover (`Mathlib` proves fpqc descent
of *morphisms*, which this project extends in
`RequestProject/Verified/FpqcMorphismDescentGeneral.lean`, and fpqc descent of a few
*properties* of morphisms, but neither of *objects*).

Therefore this file isolates exactly one geometric input, as an explicit structure
whose fields are actual data — the actual quotient scheme, the actual affine
faithfully flat quotient morphism from the actual prequotient, the actual invariance
of the actual antidiagonal action, and the actual torsor comparison — and proves
everything else:

* `ContractedProductQuotient.descend` — descent of invariant morphisms (an actual
  factorisation theorem, from `VasiuICM.IsOverCover.descend`);
* `ContractedProductQuotient.mulQ`, `oneQ`, `invQ` and the **descended commutative
  group structure** `ContractedProductQuotient.grpObj`,
  `ContractedProductQuotient.isCommMonObj`, with `q` an actual homomorphism
  (`ContractedProductQuotient.isMonHom_q`) — the group law is *constructed*, not
  assumed;
* `ContractedProductQuotient.group` — the resulting actual commutative group scheme
  over `S`;
* `ContractedProductQuotient.projQ` — the actual projection `E ×^K V → A`, an actual
  homomorphism, and `ContractedProductQuotient.inclV` — the actual inclusion
  `V → E ×^K V`, an actual homomorphism, with `inclV ≫ projQ = 1`;
* `ContractedProductQuotient.existsUnique_liftV` — the **kernel identification**: `V`
  is the actual categorical kernel of `E ×^K V → A`;
* `ContractedProductQuotient.u` — the actual canonical map `E → E ×^K V`,
  `e ↦ [e, 0]`, an actual homomorphism over `A` inducing `φ` on kernels.

No `axiom`, no `sorry`, and nothing here assumes the pushout, the group law, the
kernel identification or any universal property.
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

/-! ## 1. Algebra of the antidiagonal action -/

section ActionAlgebra

variable (X : VectorExtensionByGroup A K) (φ : LocallyFreeVectorGroupHom K V)

/-- The antidiagonal action is compatible with the group law of the prequotient:
translating two points and multiplying is translating the product. -/
theorem actPt_mul {Z : Over S} (k k' : Z ⟶ K.toGroup.overObj) (p p' : Z ⟶ X.prequotient V) :
    X.actPt φ k p * X.actPt φ k' p' = X.actPt φ (k * k') (p * p') := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [MonObj.mul_comp, VectorExtensionByGroup.actPt_comp_fst, VectorExtensionByGroup.actPt_comp_fst, VectorExtensionByGroup.actPt_comp_fst, MonObj.mul_comp,
      MonObj.mul_comp, mul_mul_mul_comm]
  · rw [MonObj.mul_comp, VectorExtensionByGroup.actPt_comp_snd, VectorExtensionByGroup.actPt_comp_snd, VectorExtensionByGroup.actPt_comp_snd, MonObj.mul_comp,
      MonObj.mul_comp, mul_inv, mul_mul_mul_comm]

/-- The antidiagonal action commutes with inversion. -/
theorem actPt_inv {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V) :
    (X.actPt φ k p)⁻¹ = X.actPt φ k⁻¹ p⁻¹ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [GrpObj.inv_comp, VectorExtensionByGroup.actPt_comp_fst, VectorExtensionByGroup.actPt_comp_fst, GrpObj.inv_comp, mul_inv,
      GrpObj.inv_comp]
  · rw [GrpObj.inv_comp, VectorExtensionByGroup.actPt_comp_snd, VectorExtensionByGroup.actPt_comp_snd, GrpObj.inv_comp, mul_inv,
      GrpObj.inv_comp, inv_inv]

end ActionAlgebra

end VectorExtensionByGroup

/-! ### Morphisms of extensions, read through the identified kernel inclusions

`IsMorphismOverLF` is stated with the automatically induced map of kernels; for
the contracted product it is much more convenient to work with the identified
inclusions `i : K → E`.  The two lemmas below translate between the two forms
in both directions, with no new hypotheses. -/

/-- The product of two homomorphisms into a commutative group object is a
homomorphism. -/
theorem isMonHom_mul {M N : Over S} [MonObj M] [GrpObj N] [IsCommMonObj N]
    (f g : M ⟶ N) [IsMonHom f] [IsMonHom g] : IsMonHom (f * g) := by
  refine isMonHom_of_pointwise _ ?_ ?_
  · intro T
    rw [MonObj.comp_mul, MonObj.one_comp, MonObj.one_comp, one_mul]
  · intro T a b
    rw [MonObj.comp_mul, MonObj.mul_comp, MonObj.mul_comp, MonObj.comp_mul,
      MonObj.comp_mul, mul_mul_mul_comm]

/-- **A morphism of extensions over `ψ` restricts to `ψ` on the identified
kernels** (proved from the defining property of `kerMap`). -/
theorem IsMorphismOverLF.inclK_comp {ψ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} (h : IsMorphismOverLF ψ X Y f) :
    X.inclK ≫ f = ψ.overHom ≫ Y.inclK := by
  have hk := h.ker_compat
  have hXi : X.kerIso.symm.overHom ≫ X.kerIso.overHom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show inv X.kerIso.toHom ≫ X.kerIso.toHom = 𝟙 _
    simp
  have hYi : Y.kerIso.overHom ≫ Y.kerIso.symm.overHom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show Y.kerIso.toHom ≫ inv Y.kerIso.toHom = 𝟙 _
    simp
  have h2 : X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f h.over_A ≫ Y.incl
      = (X.kerIso.overHom ≫ ψ.overHom) ≫ Y.inclK := by
    have hYi' : ∀ {W : Over S} (t : Y.toMessingVectorExtension.ker.overObj ⟶ W),
        Y.kerIso.overHom ≫ Y.kerIso.symm.overHom ≫ t = t := by
      intro W t
      rw [← Category.assoc, hYi, Category.id_comp]
    rw [VectorExtensionByGroup.inclK, ← hk]
    simp only [Category.assoc, hYi']
  calc X.inclK ≫ f = X.kerIso.symm.overHom ≫ (X.incl ≫ f) := by
        rw [VectorExtensionByGroup.inclK, Category.assoc]
    _ = X.kerIso.symm.overHom ≫
          (X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f h.over_A ≫ Y.incl) := by
        rw [MessingVectorExtension.kerMap_comp_incl]
    _ = ψ.overHom ≫ Y.inclK := by
        rw [h2, ← Category.assoc, ← Category.assoc, hXi, Category.id_comp]

/-- **Conversely**, a homomorphism over `A` which restricts to `ψ` on the
identified kernels is a morphism of extensions over `ψ`. -/
theorem isMorphismOverLF_of_inclK {ψ : LocallyFreeVectorGroupHom K V}
    {X : VectorExtensionByGroup A K} {Y : VectorExtensionByGroup A V}
    {f : X.E.overObj ⟶ Y.E.overObj} [IsMonHom f] (hA : f ≫ Y.proj = X.proj)
    (hk : X.inclK ≫ f = ψ.overHom ≫ Y.inclK) : IsMorphismOverLF ψ X Y f := by
  have hXi : X.kerIso.overHom ≫ X.kerIso.symm.overHom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show X.kerIso.toHom ≫ inv X.kerIso.toHom = 𝟙 _
    simp
  have hYi : Y.kerIso.symm.overHom ≫ Y.kerIso.overHom = 𝟙 _ := by
    apply Over.OverMorphism.ext
    show inv Y.kerIso.toHom ≫ Y.kerIso.toHom = 𝟙 _
    simp
  refine ⟨inferInstance, hA, ?_⟩
  have hEq : X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension f hA
      = X.kerIso.overHom ≫ ψ.overHom ≫ Y.kerIso.symm.overHom := by
    refine MessingVectorExtension.kerMap_eq f hA _ ?_
    calc (X.kerIso.overHom ≫ ψ.overHom ≫ Y.kerIso.symm.overHom) ≫ Y.incl
        = X.kerIso.overHom ≫ (ψ.overHom ≫ Y.inclK) := by
          rw [VectorExtensionByGroup.inclK]
          simp only [Category.assoc]
      _ = X.kerIso.overHom ≫ (X.inclK ≫ f) := by rw [hk]
      _ = X.incl ≫ f := by
          rw [VectorExtensionByGroup.inclK, ← Category.assoc, ← Category.assoc, hXi,
            Category.id_comp]
  rw [hEq, Category.assoc, Category.assoc, hYi, Category.comp_id]

/-! ### Two general descent facts that the pinned Mathlib does not provide

Both are the standard statements that a property of morphisms of schemes is
*fppf local on the source* (Stacks 02VL for flatness, 02VM for local finite
presentation).  They are general theorems about arbitrary schemes; neither
mentions vector groups, extensions or pushouts, and neither can be specialised
to the statement being constructed here.  They are carried as explicit named
hypotheses of the packaging theorems below, never as axioms. -/

/-- **Flatness is fppf local on the source** (Stacks 02VL): if `c` is an fppf
cover and `c ≫ g` is flat, then `g` is flat. -/
def FlatIsFppfLocalOnSource : Prop :=
  ∀ {P Q T : Scheme.{u}} (c : P ⟶ Q) (g : Q ⟶ T), Flat c → Surjective c →
    LocallyOfFinitePresentation c → Flat (c ≫ g) → Flat g

/-- **Local finite presentation is fppf local on the source** (Stacks 02VM): if
`c` is an fppf cover and `c ≫ g` is locally of finite presentation, then so is
`g`. -/
def LocallyOfFinitePresentationIsFppfLocalOnSource : Prop :=
  ∀ {P Q T : Scheme.{u}} (c : P ⟶ Q) (g : Q ⟶ T), Flat c → Surjective c →
    LocallyOfFinitePresentation c → LocallyOfFinitePresentation (c ≫ g) →
    LocallyOfFinitePresentation g

/-! ## 2. The isolated geometric input: the quotient of the prequotient -/

/-- **The single geometric input of the contracted-product construction.**

Given an actual extension `X` of `A` by the locally free vector group `K` and an
actual homomorphism `φ : K → V`, this structure records the actual quotient of the
actual prequotient `E ×_S V` by the actual antidiagonal `K`-action:

* `Q` — the actual scheme over `S` (not a sheaf, not a presheaf, not a quotient
  relation);
* `q` — the actual quotient morphism from the actual prequotient;
* `isCover` — `q` is an actual affine faithfully flat (hence fpqc) cover;
* `invariant` — `q` is actually invariant under the actual antidiagonal action;
* `exists_translation` — the actual torsor property: two points of the prequotient
  with the same image are actually related by the action.

Together the last two say that the actual comparison morphism
`K ×_S (E ×_S V) → (E ×_S V) ×_Q (E ×_S V)` is an actual isomorphism
(`ContractedProductQuotient.isIso_torsorCompareQ`).

This is exactly the *effectivity* half of fpqc descent for this one affine torsor;
everything else in the contracted-product construction is proved from it. -/
structure ContractedProductQuotient (X : VectorExtensionByGroup A K)
    (φ : LocallyFreeVectorGroupHom K V) where
  /-- The actual quotient scheme over `S`. -/
  Q : Over S
  /-- The actual quotient morphism from the actual prequotient `E ×_S V`. -/
  q : X.prequotient V ⟶ Q
  /-- The quotient morphism is an actual affine faithfully flat cover. -/
  isCover : IsOverCover q
  /-- The quotient morphism is invariant under the antidiagonal action. -/
  invariant : ∀ {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
    X.actPt φ k p ≫ q = p ≫ q
  /-- Two points with the same image are related by the action (torsor property). -/
  exists_translation : ∀ {Z : Over S} (p₁ p₂ : Z ⟶ X.prequotient V), p₁ ≫ q = p₂ ≫ q →
    ∃ k : Z ⟶ K.toGroup.overObj, X.actPt φ k p₁ = p₂

namespace ContractedProductQuotient

variable {X : VectorExtensionByGroup A K} {φ : LocallyFreeVectorGroupHom K V}
  (D : ContractedProductQuotient X φ)

/-- The translation relating two points with the same image is unique (freeness of
the antidiagonal action). -/
theorem unique_translation {Z : Over S} {p : Z ⟶ X.prequotient V}
    {k k' : Z ⟶ K.toGroup.overObj} (h : X.actPt φ k p = X.actPt φ k' p) : k = k' := by
  have h' : X.actPt φ (k * k'⁻¹) p = p := by
    rw [← X.actPt_actPt φ k'⁻¹ k p, h, X.actPt_actPt φ k'⁻¹ k' p, mul_inv_cancel,
      X.actPt_one φ p]
  have := (X.actPt_eq_self_iff φ (k * k'⁻¹) p).1 h'
  rwa [mul_inv_eq_one] at this

/-- **Descent of invariant morphisms through the quotient** (proved). -/
theorem descend {T : Over S} (g : X.prequotient V ⟶ T)
    (hg : ∀ {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
      X.actPt φ k p ≫ g = p ≫ g) :
    ∃! f : D.Q ⟶ T, D.q ≫ f = g := by
  refine D.isCover.descend g ?_
  intro Z p₁ p₂ h
  obtain ⟨k, hk⟩ := D.exists_translation p₁ p₂ h
  rw [← hk, hg]

/-- The chosen descent of an invariant morphism. -/
def descendHom {T : Over S} (g : X.prequotient V ⟶ T)
    (hg : ∀ {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
      X.actPt φ k p ≫ g = p ≫ g) : D.Q ⟶ T :=
  (D.descend g hg).choose

@[simp] theorem comp_descendHom {T : Over S} (g : X.prequotient V ⟶ T)
    (hg : ∀ {Z : Over S} (k : Z ⟶ K.toGroup.overObj) (p : Z ⟶ X.prequotient V),
      X.actPt φ k p ≫ g = p ≫ g) : D.q ≫ D.descendHom g hg = g :=
  (D.descend g hg).choose_spec.1

/-! ## 3. The descended commutative group structure -/

/-- The product cover `q × q`, along which the multiplication is descended. -/
theorem isCover_qq : IsOverCover (D.q ⊗ₘ D.q) := D.isCover.tensor D.isCover

/-- **Descent along the product cover** (proved). -/
theorem descend₂ {T : Over S} (g : X.prequotient V ⊗ X.prequotient V ⟶ T)
    (hg : ∀ {Z : Over S} (k k' : Z ⟶ K.toGroup.overObj) (p p' : Z ⟶ X.prequotient V),
      lift (X.actPt φ k p) (X.actPt φ k' p') ≫ g = lift p p' ≫ g) :
    ∀ {Z : Over S} (r₁ r₂ : Z ⟶ X.prequotient V ⊗ X.prequotient V),
      r₁ ≫ (D.q ⊗ₘ D.q) = r₂ ≫ (D.q ⊗ₘ D.q) → r₁ ≫ g = r₂ ≫ g := by
  intro Z r₁ r₂ h
  have h₁ : (r₁ ≫ fst _ _) ≫ D.q = (r₂ ≫ fst _ _) ≫ D.q := by
    have := congrArg (· ≫ fst _ _) h
    simpa [Category.assoc, tensorHom_fst] using! this
  have h₂ : (r₁ ≫ snd _ _) ≫ D.q = (r₂ ≫ snd _ _) ≫ D.q := by
    have := congrArg (· ≫ snd _ _) h
    simpa [Category.assoc, tensorHom_snd] using! this
  obtain ⟨k, hk⟩ := D.exists_translation _ _ h₁
  obtain ⟨k', hk'⟩ := D.exists_translation _ _ h₂
  have e₁ : r₁ = lift (r₁ ≫ fst _ _) (r₁ ≫ snd _ _) :=
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have e₂ : r₂ = lift (X.actPt φ k (r₁ ≫ fst _ _)) (X.actPt φ k' (r₁ ≫ snd _ _)) := by
    rw [hk, hk']
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [e₂, hg, ← e₁]

/-- The morphism of the prequotient whose descent is the multiplication of the
contracted product. -/
def mulPre : X.prequotient V ⊗ X.prequotient V ⟶ D.Q := (fst _ _ * snd _ _) ≫ D.q

theorem mulPre_invariant {Z : Over S} (k k' : Z ⟶ K.toGroup.overObj)
    (p p' : Z ⟶ X.prequotient V) :
    lift (X.actPt φ k p) (X.actPt φ k' p') ≫ D.mulPre = lift p p' ≫ D.mulPre := by
  rw [mulPre, ← Category.assoc, ← Category.assoc, MonObj.comp_mul, MonObj.comp_mul,
    lift_fst, lift_snd, lift_fst, lift_snd, X.actPt_mul φ k k' p p', D.invariant]

/-- **The multiplication of the contracted product**, descended along the product
cover (constructed, not assumed). -/
def mulQ : D.Q ⊗ D.Q ⟶ D.Q :=
  ((D.isCover_qq).descend D.mulPre (D.descend₂ D.mulPre D.mulPre_invariant)).choose

@[simp] theorem qq_comp_mulQ : (D.q ⊗ₘ D.q) ≫ D.mulQ = D.mulPre :=
  ((D.isCover_qq).descend D.mulPre (D.descend₂ D.mulPre D.mulPre_invariant)).choose_spec.1

/-- **The multiplication on points of the quotient**: the image of a product is the
product of the images. -/
theorem lift_comp_mulQ {Z : Over S} (p p' : Z ⟶ X.prequotient V) :
    lift (p ≫ D.q) (p' ≫ D.q) ≫ D.mulQ = (p * p') ≫ D.q := by
  have h : lift (p ≫ D.q) (p' ≫ D.q) = lift p p' ≫ (D.q ⊗ₘ D.q) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [h, Category.assoc, qq_comp_mulQ, mulPre, ← Category.assoc, MonObj.comp_mul,
    lift_fst, lift_snd]

/-- **The unit of the contracted product**. -/
def oneQ : 𝟙_ (Over S) ⟶ D.Q := (1 : 𝟙_ (Over S) ⟶ X.prequotient V) ≫ D.q

theorem invPre_invariant {Z : Over S} (k : Z ⟶ K.toGroup.overObj)
    (p : Z ⟶ X.prequotient V) :
    X.actPt φ k p ≫ (𝟙 (X.prequotient V))⁻¹ ≫ D.q = p ≫ (𝟙 (X.prequotient V))⁻¹ ≫ D.q := by
  rw [← Category.assoc, ← Category.assoc, GrpObj.comp_inv, GrpObj.comp_inv,
    Category.comp_id, Category.comp_id, X.actPt_inv φ k p, D.invariant]

/-- **The inverse of the contracted product**, descended along the cover. -/
def invQ : D.Q ⟶ D.Q :=
  D.descendHom ((𝟙 (X.prequotient V))⁻¹ ≫ D.q) D.invPre_invariant

@[simp] theorem q_comp_invQ : D.q ≫ D.invQ = (𝟙 (X.prequotient V))⁻¹ ≫ D.q :=
  D.comp_descendHom _ _

/-- The inverse on points of the quotient. -/
theorem comp_invQ {Z : Over S} (p : Z ⟶ X.prequotient V) :
    (p ≫ D.q) ≫ D.invQ = p⁻¹ ≫ D.q := by
  rw [Category.assoc, q_comp_invQ, ← Category.assoc, GrpObj.comp_inv, Category.comp_id]

/-- **The descended monoid-object structure on the contracted product.** -/
instance monObj : MonObj D.Q where
  one := D.oneQ
  mul := D.mulQ
  one_mul := by
    refine ((IsOverCover.id (𝟙_ (Over S))).tensor D.isCover).eq_of_comp_eq ?_
    have hL : (𝟙 (𝟙_ (Over S)) ⊗ₘ D.q) ≫ (D.oneQ ▷ D.Q)
        = lift ((1 : 𝟙_ (Over S) ⊗ X.prequotient V ⟶ X.prequotient V) ≫ D.q)
            (snd _ _ ≫ D.q) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst, ← Category.assoc, tensorHom_fst,
          Category.assoc, Category.id_comp, oneQ, ← Category.assoc, MonObj.comp_one]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, tensorHom_snd]
    rw [← Category.assoc, hL, lift_comp_mulQ, one_mul, leftUnitor_hom, tensorHom_snd]
  mul_one := by
    refine (D.isCover.tensor (IsOverCover.id (𝟙_ (Over S)))).eq_of_comp_eq ?_
    have hL : (D.q ⊗ₘ 𝟙 (𝟙_ (Over S))) ≫ (D.Q ◁ D.oneQ)
        = lift (fst _ _ ≫ D.q)
            ((1 : X.prequotient V ⊗ 𝟙_ (Over S) ⟶ X.prequotient V) ≫ D.q) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerLeft_fst, lift_fst, tensorHom_fst]
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc, tensorHom_snd,
          Category.assoc, Category.id_comp, oneQ, ← Category.assoc, MonObj.comp_one]
    rw [← Category.assoc, hL, lift_comp_mulQ, mul_one, rightUnitor_hom, tensorHom_fst]
  mul_assoc := by
    refine ((D.isCover_qq).tensor D.isCover).eq_of_comp_eq ?_
    have hL : ((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (D.mulQ ▷ D.Q)
        = lift (((fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _)) ≫ D.q) (snd _ _ ≫ D.q) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst, ← Category.assoc, tensorHom_fst,
          Category.assoc, qq_comp_mulQ, mulPre, ← Category.assoc, MonObj.comp_mul]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, tensorHom_snd]
    have hR0 : (((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (α_ D.Q D.Q D.Q).hom) ≫ (D.Q ◁ D.mulQ)
        = lift ((fst _ _ ≫ fst _ _) ≫ D.q)
            (((fst _ _ ≫ snd _ _) * snd _ _) ≫ D.q) := by
      have hs : (((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (α_ D.Q D.Q D.Q).hom) ≫ snd _ _
          = lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (D.q ⊗ₘ D.q) := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc, hs,
          Category.assoc, qq_comp_mulQ, mulPre, ← Category.assoc, MonObj.comp_mul,
          lift_fst, lift_snd]
    calc ((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (D.mulQ ▷ D.Q) ≫ D.mulQ
        = (((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (D.mulQ ▷ D.Q)) ≫ D.mulQ := by
          rw [Category.assoc]
      _ = ((((fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _)) * snd _ _)) ≫ D.q := by
          rw [hL, lift_comp_mulQ]
      _ = (((fst _ _ ≫ fst _ _) * ((fst _ _ ≫ snd _ _) * snd _ _))) ≫ D.q := by
          rw [mul_assoc]
      _ = ((((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (α_ D.Q D.Q D.Q).hom) ≫ (D.Q ◁ D.mulQ)) ≫ D.mulQ := by
          rw [hR0, lift_comp_mulQ]
      _ = ((D.q ⊗ₘ D.q) ⊗ₘ D.q) ≫ (α_ D.Q D.Q D.Q).hom ≫ (D.Q ◁ D.mulQ) ≫ D.mulQ := by
          simp only [Category.assoc]

/-! ## 4. The descended commutative group scheme -/

/-- **The quotient morphism is an actual homomorphism** for the descended
structure (proved, not assumed). -/
instance isMonHom_q : IsMonHom D.q := by
  refine isMonHom_of_pointwise D.q ?_ ?_
  · intro T
    show (1 : T ⟶ X.prequotient V) ≫ D.q = toUnit T ≫ D.oneQ
    rw [oneQ, ← Category.assoc, MonObj.comp_one]
  · intro T a b
    show (a * b) ≫ D.q = lift (a ≫ D.q) (b ≫ D.q) ≫ D.mulQ
    rw [lift_comp_mulQ]

/-- **The descended group-object structure on the contracted product**: the
inverse is the descent of `p ↦ p⁻¹`, and the group axioms are proved by
cancelling the actual cover `q`. -/
instance grpObj : GrpObj D.Q where
  toMonObj := D.monObj
  inv := D.invQ
  left_inv := by
    show D.invQ * 𝟙 D.Q = (1 : D.Q ⟶ D.Q)
    refine D.isCover.eq_of_comp_eq ?_
    have h := MonObj.mul_comp ((𝟙 (X.prequotient V))⁻¹) (𝟙 (X.prequotient V)) D.q
    rw [Category.id_comp, inv_mul_cancel, MonObj.one_comp] at h
    rw [MonObj.comp_mul, D.q_comp_invQ, Category.comp_id, MonObj.comp_one]
    exact h.symm
  right_inv := by
    show 𝟙 D.Q * D.invQ = (1 : D.Q ⟶ D.Q)
    refine D.isCover.eq_of_comp_eq ?_
    have h := MonObj.mul_comp (𝟙 (X.prequotient V)) ((𝟙 (X.prequotient V))⁻¹) D.q
    rw [Category.id_comp, mul_inv_cancel, MonObj.one_comp] at h
    rw [MonObj.comp_mul, D.q_comp_invQ, Category.comp_id, MonObj.comp_one]
    exact h.symm

/-- **The descended group law is commutative** (proved by cancelling the actual
product cover `q ⊗ q`). -/
instance isCommMonObj : IsCommMonObj D.Q where
  mul_comm := by
    show (β_ D.Q D.Q).hom ≫ D.mulQ = D.mulQ
    refine D.isCover_qq.eq_of_comp_eq ?_
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, qq_comp_mulQ,
      mulPre, ← Category.assoc, MonObj.comp_mul, braiding_hom_fst,
      braiding_hom_snd, mul_comm]

/-- **The contracted product `E ×^K V` as an actual commutative group scheme over
`S`** — an actual scheme with an actual descended group law, not a sheaf and not
a quotient relation. -/
def group : CommGroupSchemeOver S := CommGroupSchemeOver.ofOverComm D.Q

@[simp] theorem group_overObj : D.group.overObj = D.Q := rfl

/-! ## 5. Projection, inclusion, and the canonical map `E → E ×^K V` -/

/-- **A descended morphism is a homomorphism** as soon as the morphism it
descends is one (proved by cancelling the actual covers `q` and `q ⊗ q`). -/
theorem isMonHom_of_cover {T : Over S} [MonObj T] {f : D.Q ⟶ T}
    (g : X.prequotient V ⟶ T) [IsMonHom g] (h : D.q ≫ f = g) : IsMonHom f where
  one_hom := by
    show D.oneQ ≫ f = η[T]
    rw [oneQ, Category.assoc, h, MonObj.one_comp]
    exact (MonObj.one_eq_one T).symm
  mul_hom := by
    show D.mulQ ≫ f = (f ⊗ₘ f) ≫ μ[T]
    refine D.isCover_qq.eq_of_comp_eq ?_
    have hL : (D.q ⊗ₘ D.q) ≫ D.mulQ ≫ f
        = (fst _ _ ≫ g) * (snd _ _ ≫ g) := by
      rw [← Category.assoc, qq_comp_mulQ, mulPre, Category.assoc, h, MonObj.mul_comp]
    have hR : (D.q ⊗ₘ D.q) ≫ (f ⊗ₘ f) ≫ μ[T]
        = (fst _ _ ≫ g) * (snd _ _ ≫ g) := by
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, h, MonObj.mul_eq_mul T,
        MonObj.comp_mul, tensorHom_fst, tensorHom_snd]
    rw [hL, hR]

/-- The neutral point of the prequotient is `(0, 0)`. -/
theorem one_prequotient {Z : Over S} : (1 : Z ⟶ X.prequotient V) = lift 1 1 :=
  CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, MonObj.one_comp])
    (by rw [lift_snd, MonObj.one_comp])

/-- The group law of the prequotient is componentwise. -/
theorem lift_mul_lift {Z : Over S} (a b : Z ⟶ X.E.overObj)
    (c d : Z ⟶ V.toGroup.overObj) : lift a c * lift b d = lift (a * b) (c * d) :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [MonObj.mul_comp, lift_fst, lift_fst, lift_fst])
    (by rw [MonObj.mul_comp, lift_snd, lift_snd, lift_snd])

/-- **The projection `E ×^K V → A`**, descended from the first projection of the
prequotient (constructed, not assumed). -/
def projQ : D.Q ⟶ A.overObj :=
  D.descendHom (fst _ _ ≫ X.proj) (fun k p => X.actPt_comp_projA φ k p)

@[simp] theorem q_comp_projQ : D.q ≫ D.projQ = fst _ _ ≫ X.proj :=
  D.comp_descendHom _ _

instance isMonHom_projQ : IsMonHom D.projQ := D.isMonHom_of_cover _ D.q_comp_projQ

/-- **The inclusion `V → E ×^K V`**, `v ↦ [0, v]`. -/
def inclV : V.toGroup.overObj ⟶ D.Q := lift 1 (𝟙 _) ≫ D.q

/-- **The canonical map `u : E → E ×^K V`**, `e ↦ [e, 0]`. -/
def u : X.E.overObj ⟶ D.Q := lift (𝟙 _) 1 ≫ D.q

instance isMonHom_one_E : IsMonHom (1 : V.toGroup.overObj ⟶ X.E.overObj) :=
  inferInstanceAs (IsMonHom (toUnit _ ≫ η[X.E.overObj]))

instance isMonHom_one_V : IsMonHom (1 : X.E.overObj ⟶ V.toGroup.overObj) :=
  inferInstanceAs (IsMonHom (toUnit _ ≫ η[V.toGroup.overObj]))

instance isMonHom_inclV : IsMonHom D.inclV :=
  inferInstanceAs (IsMonHom (lift (1 : V.toGroup.overObj ⟶ X.E.overObj) (𝟙 _) ≫ D.q))

instance isMonHom_u : IsMonHom D.u :=
  inferInstanceAs (IsMonHom (lift (𝟙 _) (1 : X.E.overObj ⟶ V.toGroup.overObj) ≫ D.q))

@[simp] theorem comp_inclV {Z : Over S} (v : Z ⟶ V.toGroup.overObj) :
    v ≫ D.inclV = lift 1 v ≫ D.q := by
  rw [inclV, ← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]

@[simp] theorem comp_u {Z : Over S} (e : Z ⟶ X.E.overObj) :
    e ≫ D.u = lift e 1 ≫ D.q := by
  rw [u, ← Category.assoc, comp_lift, MonObj.comp_one, Category.comp_id]

@[simp] theorem inclV_comp_projQ : D.inclV ≫ D.projQ = 1 := by
  rw [inclV, Category.assoc, q_comp_projQ, ← Category.assoc, lift_fst, MonObj.one_comp]

@[simp] theorem u_comp_projQ : D.u ≫ D.projQ = X.proj := by
  rw [u, Category.assoc, q_comp_projQ, ← Category.assoc, lift_fst, Category.id_comp]

/-- **The kernel square of the pushout commutes**: `u ∘ i = j ∘ φ`, i.e.
`[i(k), 0] = [0, φ(k)]`, which is exactly the antidiagonal relation. -/
theorem inclK_comp_u : X.inclK ≫ D.u = φ.overHom ≫ D.inclV := by
  rw [comp_u, comp_inclV]
  have h : X.actPt φ (𝟙 (K.toGroup.overObj)) (lift 1 φ.overHom) = lift X.inclK 1 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [VectorExtensionByGroup.actPt_comp_fst, lift_fst, lift_fst, Category.id_comp, one_mul]
    · rw [VectorExtensionByGroup.actPt_comp_snd, lift_snd, lift_snd, Category.id_comp, mul_inv_cancel]
  rw [← h, D.invariant]

/-- **Every point of the contracted product is `u(e) + j(v)`** on the cover: the
quotient morphism decomposes as `q = (u ∘ pr₁) · (j ∘ pr₂)`. -/
theorem q_eq_mul : D.q = (fst _ _ ≫ D.u) * (snd _ _ ≫ D.inclV) := by
  rw [comp_u, comp_inclV, ← MonObj.mul_comp, lift_mul_lift, one_mul, mul_one,
    lift_fst_snd, Category.id_comp]

/-- **The inclusion of `V` is a monomorphism** (freeness of the antidiagonal
action). -/
instance inclV_mono : Mono D.inclV := by
  constructor
  intro Z g₁ g₂ hg
  rw [comp_inclV, comp_inclV] at hg
  obtain ⟨k, hk⟩ := D.exists_translation _ _ hg
  have hk1 : k = 1 := by
    have h1 := congrArg (fun t => t ≫ fst _ _) hk
    simp only [VectorExtensionByGroup.actPt_comp_fst, lift_fst, one_mul] at h1
    have h2 : k ≫ X.inclK = (1 : Z ⟶ K.toGroup.overObj) ≫ X.inclK := by
      rw [MonObj.one_comp, h1]
    exact (cancel_mono X.inclK).1 h2
  have h2 := congrArg (fun t => t ≫ snd _ _) hk
  simp only [VectorExtensionByGroup.actPt_comp_snd, lift_snd, hk1, MonObj.one_comp, inv_one, mul_one] at h2
  exact h2

/-- **The kernel of `E ×^K V → A` is actually `V`**: every point of the
contracted product killed by the projection factors uniquely through `j`.  This
is the global kernel identification, proved — not a statement about ranks or
local isomorphisms. -/
theorem existsUnique_liftV {Z : Over S} (h : Z ⟶ D.Q) (hh : h ≫ D.projQ = 1) :
    ∃! g : Z ⟶ V.toGroup.overObj, g ≫ D.inclV = h := by
  obtain ⟨Z', c', l, hc', hl⟩ := D.isCover.baseChange h
  have he : (l ≫ fst _ _) ≫ X.proj = 1 := by
    have h1 : l ≫ (fst _ _ ≫ X.proj) = c' ≫ h ≫ D.projQ := by
      rw [← D.q_comp_projQ, ← Category.assoc, hl, Category.assoc]
    rw [Category.assoc, h1, hh, MonObj.comp_one]
  obtain ⟨k, hk, -⟩ := X.existsUnique_liftKer (l ≫ fst _ _) he
  set g' : Z' ⟶ V.toGroup.overObj := (l ≫ snd _ _) * (k ≫ φ.overHom) with hg'def
  have hact : X.actPt φ k (lift 1 g') = l := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [VectorExtensionByGroup.actPt_comp_fst, lift_fst, one_mul, hk]
    · rw [VectorExtensionByGroup.actPt_comp_snd, lift_snd, hg'def, mul_assoc, mul_inv_cancel, mul_one]
  have key : g' ≫ D.inclV = c' ≫ h := by
    rw [comp_inclV, ← hl, ← hact, D.invariant]
  have hdesc : ∃! g : Z ⟶ V.toGroup.overObj, c' ≫ g = g' := by
    refine hc'.descend g' ?_
    intro T p₁ p₂ hp
    refine (cancel_mono D.inclV).1 ?_
    rw [Category.assoc, key, Category.assoc, key, ← Category.assoc, ← Category.assoc, hp]
  obtain ⟨g, hg, -⟩ := hdesc
  refine ⟨g, ?_, ?_⟩
  · refine hc'.eq_of_comp_eq ?_
    rw [← Category.assoc, hg, key]
  · intro y hy
    refine (cancel_mono D.inclV).1 ?_
    rw [hy]
    refine hc'.eq_of_comp_eq ?_
    rw [← Category.assoc, hg, key]

/-- **The projection of the contracted product is an epimorphism.** -/
theorem epi_projQ : Epi D.projQ := by
  haveI : Epi (D.u ≫ D.projQ) := by rw [u_comp_projQ]; infer_instance
  exact epi_of_epi D.u D.projQ

/-! ## 6. The contracted product as an actual extension of `A` by `V` -/

section Package

/-- The projection of the contracted product is surjective (proved: it is
surjective already after composing with the canonical map `u`). -/
theorem surjective_projQ : Surjective D.projQ.left := by
  haveI : Surjective (D.u.left ≫ D.projQ.left) := by
    rw [← Over.comp_left, u_comp_projQ]
    exact X.toMessingVectorExtension.proj_surjective
  exact Surjective.of_comp D.u.left D.projQ.left

/-- The first projection of the prequotient is flat: it is the base change of
`V → S`. -/
theorem flat_fst (hVflat : Flat V.toGroup.hom) :
    Flat (fst X.E.overObj V.toGroup.overObj).left :=
  MorphismProperty.pullback_fst (P := @Flat) _ _ hVflat

/-- The first projection of the prequotient is locally of finite presentation:
it is the base change of `V → S`. -/
theorem lfp_fst (hVlfp : LocallyOfFinitePresentation V.toGroup.hom) :
    LocallyOfFinitePresentation (fst X.E.overObj V.toGroup.overObj).left :=
  MorphismProperty.pullback_fst (P := @LocallyOfFinitePresentation) _ _ hVlfp

/-- **Flatness of the descended projection**, from flatness of the projection of
the prequotient and the fppf-local-on-source descent of flatness. -/
theorem flat_projQ (hq : LocallyOfFinitePresentation D.q.left)
    (hVflat : Flat V.toGroup.hom) (hFlat : FlatIsFppfLocalOnSource.{u}) :
    Flat D.projQ.left := by
  refine hFlat D.q.left D.projQ.left D.isCover.flat D.isCover.surjective hq ?_
  rw [← Over.comp_left, q_comp_projQ, Over.comp_left]
  haveI := flat_fst (X := X) hVflat
  haveI := X.toMessingVectorExtension.proj_flat
  infer_instance

/-- **Local finite presentation of the descended projection**, from the same
property for the prequotient and the fppf-local-on-source descent. -/
theorem lfp_projQ (hq : LocallyOfFinitePresentation D.q.left)
    (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (hLfp : LocallyOfFinitePresentationIsFppfLocalOnSource.{u}) :
    LocallyOfFinitePresentation D.projQ.left := by
  refine hLfp D.q.left D.projQ.left D.isCover.flat D.isCover.surjective hq ?_
  rw [← Over.comp_left, q_comp_projQ, Over.comp_left]
  haveI := lfp_fst (X := X) hVlfp
  haveI := X.toMessingVectorExtension.proj_locallyOfFinitePresentation
  infer_instance

/-- **The auxiliary fppf inputs** used to package the contracted product as a
Messing extension: the actual descended projection `E ×^K V → A` must be flat
and locally of finite presentation, so that it is an fppf projection in the sense
of `MessingVectorExtension`.  Nothing here mentions the pushout, the group law or
the kernel.

These are exactly the two properties of the projection that
`MessingVectorExtension` requires; `Inputs.of_fppfLocalOnSource` recovers the
formulation of round 6E, in which they were deduced from local finite
presentation of the quotient morphism, flatness and local finite presentation of
`V → S`, and the two general fppf-local-on-source descent facts (Stacks
02VL/02VM). -/
structure Inputs : Prop where
  /-- The descended projection is flat. -/
  proj_flat : Flat D.projQ.left
  /-- The descended projection is locally of finite presentation. -/
  proj_lfp : LocallyOfFinitePresentation D.projQ.left

/-- **The round-6E formulation of the auxiliary fppf inputs**: local finite
presentation of the actual quotient morphism, flatness and local finite
presentation of the actual vector group `V → S`, and the two general
fppf-local-on-source descent facts (Stacks 02VL for flatness, 02VM for local
finite presentation) together imply `Inputs`. -/
theorem Inputs.of_fppfLocalOnSource (hq : LocallyOfFinitePresentation D.q.left)
    (hVflat : Flat V.toGroup.hom) (hVlfp : LocallyOfFinitePresentation V.toGroup.hom)
    (hFlat : FlatIsFppfLocalOnSource.{u})
    (hLfp : LocallyOfFinitePresentationIsFppfLocalOnSource.{u}) : D.Inputs where
  proj_flat := D.flat_projQ hq hVflat hFlat
  proj_lfp := D.lfp_projQ hq hVlfp hLfp

/-- **The contracted product as an actual Messing vector extension of `A`**:
an actual scheme, an actual group law, an actual fppf projection to `A` and an
actual kernel identification. -/
def messing (I : D.Inputs) : MessingVectorExtension A where
  E := D.group
  ker := V.toGroup
  ker_vec := V.isVectorGroupLocally
  incl := D.inclV
  incl_isMonHom := D.isMonHom_inclV
  proj := D.projQ
  proj_isMonHom := D.isMonHom_projQ
  comp_trivial := D.inclV_comp_projQ
  proj_epi := D.epi_projQ
  incl_isKernel := fun h hh => D.existsUnique_liftV h hh
  proj_flat := I.proj_flat
  proj_surjective := D.surjective_projQ
  proj_locallyOfFinitePresentation := I.proj_lfp

/-- **The contracted product as an actual extension of `A` by `V`** in the
source-facing category of round 6D: the kernel identification is the identity,
because the kernel *is* `V`. -/
def extension (I : D.Inputs) : VectorExtensionByGroup A V where
  toMessingVectorExtension := D.messing I
  kerIso := GroupSchemeIsoOver.refl V.toGroup

end Package

/-! ## 7. The extension pushout universal property -/

section PushoutProperty

variable (I : D.Inputs)

/-- The identified kernel inclusion of the contracted product is `j : V → E ×^K V`
(the kernel identification is the identity). -/
@[simp] theorem extension_inclK : (D.extension I).inclK = D.inclV := by
  rw [VectorExtensionByGroup.inclK]
  have h : (D.extension I).kerIso.symm.overHom = 𝟙 (V.toGroup.overObj) := by
    apply Over.OverMorphism.ext
    show inv (𝟙 V.toGroup.carrier) = 𝟙 _
    simp
  rw [h, Category.id_comp]
  rfl

/-- **The canonical map `u : E → E ×^K V` is a morphism of extensions over `φ`.** -/
theorem isMorphismOverLF_u : IsMorphismOverLF φ X (D.extension I) D.u := by
  refine isMorphismOverLF_of_inclK D.u_comp_projQ ?_
  rw [extension_inclK, D.inclK_comp_u]

/-- **The contracted product is the pushout of `X` along `φ`** (Mazur–Messing I:
`φ_*X`), with structural morphism the canonical map `u`.  This is the extension
pushout universal property of round 6D, not merely a quotient universal
property. -/
theorem isExtensionPushoutLF_u : IsExtensionPushoutLF φ X (D.extension I) D.u := by
  refine ⟨D.isMorphismOverLF_u I, ?_⟩
  intro L χ W w hw
  haveI := hw.isMonHom
  have hkw : X.inclK ≫ w = φ.overHom ≫ χ.overHom ≫ W.inclK := by
    have h := hw.inclK_comp
    rwa [GroupSchemeHomOver.overHom_comp, Category.assoc] at h
  set wPre : X.prequotient V ⟶ W.E.overObj :=
    (fst _ _ ≫ w) * (snd _ _ ≫ χ.overHom ≫ W.inclK) with hwPre
  haveI : IsMonHom wPre := by
    rw [hwPre]
    exact isMonHom_mul _ _
  have hinv : ∀ {T : Over S} (k : T ⟶ K.toGroup.overObj) (p : T ⟶ X.prequotient V),
      X.actPt φ k p ≫ wPre = p ≫ wPre := by
    intro T k p
    have e1 : X.actPt φ k p ≫ (fst _ _ ≫ w)
        = (p ≫ fst _ _ ≫ w) * (k ≫ φ.overHom ≫ χ.overHom ≫ W.inclK) := by
      rw [← Category.assoc, VectorExtensionByGroup.actPt_comp_fst, MonObj.mul_comp,
        Category.assoc, Category.assoc, hkw]
    have e2 : X.actPt φ k p ≫ (snd _ _ ≫ χ.overHom ≫ W.inclK)
        = (p ≫ snd _ _ ≫ χ.overHom ≫ W.inclK)
          * (k ≫ φ.overHom ≫ χ.overHom ≫ W.inclK)⁻¹ := by
      rw [← Category.assoc, VectorExtensionByGroup.actPt_comp_snd, MonObj.mul_comp,
        Category.assoc, GrpObj.inv_comp, Category.assoc]
    rw [hwPre, MonObj.comp_mul, MonObj.comp_mul, e1, e2, mul_mul_mul_comm,
      mul_inv_cancel, mul_one]
  obtain ⟨v, hv, hvuniq⟩ := D.descend wPre hinv
  haveI : IsMonHom v := D.isMonHom_of_cover wPre hv
  have hincl : D.inclV ≫ v = χ.overHom ≫ W.inclK := by
    rw [inclV, Category.assoc, hv, hwPre, MonObj.comp_mul]
    simp only [← Category.assoc, lift_fst, lift_snd, MonObj.one_comp, Category.id_comp,
      one_mul]
  have huv : D.u ≫ v = w := by
    rw [u, Category.assoc, hv, hwPre, MonObj.comp_mul]
    simp only [← Category.assoc, lift_fst, lift_snd, MonObj.one_comp, Category.id_comp,
      mul_one]
  refine ⟨v, ⟨?_, huv⟩, ?_⟩
  · refine isMorphismOverLF_of_inclK ?_ ?_
    · refine D.isCover.eq_of_comp_eq ?_
      have hL : D.q ≫ v ≫ W.proj = fst _ _ ≫ X.proj := by
        rw [← Category.assoc, hv, hwPre, MonObj.mul_comp]
        simp only [Category.assoc, hw.over_A, VectorExtensionByGroup.inclK_comp_proj,
          MonObj.comp_one, mul_one]
      rw [hL]
      exact D.q_comp_projQ.symm
    · rw [extension_inclK, hincl]
  · rintro v' ⟨hv'm, hv'u⟩
    haveI := hv'm.isMonHom
    have hincl' : D.inclV ≫ v' = χ.overHom ≫ W.inclK := by
      have h := hv'm.inclK_comp
      rwa [extension_inclK] at h
    refine D.isCover.eq_of_comp_eq ?_
    rw [hv, q_eq_mul, MonObj.mul_comp, Category.assoc, Category.assoc, hv'u, hincl',
      hwPre]

end PushoutProperty

end ContractedProductQuotient

/-! ## 8. Discharging the round-6D pushout boundary -/

/-- **The geometric input of the whole construction, gathered for one abelian
group scheme `A`**: for every extension of `A` by a locally free vector group
`K` and every linear map `φ : K → V` there is an actual quotient of the actual
prequotient `E ×_S V` by the actual antidiagonal `K`-action, together with the
auxiliary fppf facts.

This is *strictly weaker* than the pushout statement it is used to prove: it
mentions no extension of `A` by `V`, no group law on the quotient, no kernel and
no universal property — all of these are constructed and proved in §§3–7. -/
def ContractedProductQuotients (A : CommGroupSchemeOver S) : Prop :=
  ∀ (K V : LocallyFreeVectorGroup S) (φ : LocallyFreeVectorGroupHom K V)
    (X : VectorExtensionByGroup A K), ∃ D : ContractedProductQuotient X φ, D.Inputs

/-- **The round-6D pushout boundary, discharged by the contracted product.**

Given the quotient of the prequotient by the antidiagonal action, the pushout of
every extension of `A` along every linear map of locally free vector groups
exists as an actual extension: the contracted product `E ×^K V`, with its
descended group law, its actual projection to `A`, its kernel actually
identified with `V`, and the actual canonical map `u : E → E ×^K V` satisfying
`IsExtensionPushoutLF`. -/
theorem vectorExtensionPushoutRepresentabilityLocallyFree
    {A : CommGroupSchemeOver S} (hQ : ContractedProductQuotients A) :
    VectorExtensionPushoutRepresentabilityLocallyFree A := by
  intro K V φ X
  obtain ⟨D, I⟩ := hQ K V φ X
  exact ⟨D.extension I, D.u, D.isExtensionPushoutLF_u I⟩

/-- **Reconnection with `extVecMapLF`** (public semantics unchanged): the
pushout action on classes is computed by the contracted product. -/
theorem extVecMapLF_extClassLF_contractedProduct {A : CommGroupSchemeOver S}
    (hQ : ContractedProductQuotients A) {K V : LocallyFreeVectorGroup S}
    (φ : LocallyFreeVectorGroupHom K V) (X : VectorExtensionByGroup A K)
    (D : ContractedProductQuotient X φ) (I : D.Inputs) :
    extVecMapLF (vectorExtensionPushoutRepresentabilityLocallyFree hQ) φ (extClassLF X)
      = extClassLF (D.extension I) :=
  extClassLF_eq_iff.2
    (((vectorExtensionPushoutRepresentabilityLocallyFree hQ).isExtensionPushoutLF_pushoutHom
      φ X).unique (D.isExtensionPushoutLF_u I))

/-- **Reconnection with `ExtVecRepresentationLocallyFree`** (public semantics
unchanged): a universal Messing extension represents `Ext(A, −)` for the pushout
structure supplied by the contracted product. -/
theorem extVecRepresentationLocallyFree_contractedProduct {A : CommGroupSchemeOver S}
    (hQ : ContractedProductQuotients A) (hfive : ExtensionShortFiveLemmaLocallyFree A)
    {K : LocallyFreeVectorGroup S} (U : VectorExtensionByGroup A K)
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    ExtVecRepresentationLocallyFree
      (vectorExtensionPushoutRepresentabilityLocallyFree hQ) U :=
  extVecRepresentationLocallyFree_of_isUniversal _ hfive U hU

/-- **The finite free specialization is obtained from the locally free
construction**, not from a second geometric construction: the round-6C pushout
boundary follows from the contracted product through the round-6D adapter. -/
theorem vectorExtensionPushoutRepresentability_of_contractedProduct
    {A : CommGroupSchemeOver S} (hQ : ContractedProductQuotients A) :
    VectorExtensionPushoutRepresentability A :=
  (vectorExtensionPushoutRepresentabilityLocallyFree hQ).toFinFree

end Messing
end Dieudonne
end Va3

end
