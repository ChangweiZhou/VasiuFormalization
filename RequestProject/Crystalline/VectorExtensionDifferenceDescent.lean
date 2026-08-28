import RequestProject.Crystalline.VectorExtensionShortFive

/-!
# Uniqueness of morphisms out of a representing extension, without blanket rigidity

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the classifying functor `V ↦ Ext(A, V)`, its
  representability by the universal extension, and the exact sequence
  `0 → Hom(A, V) → Hom(E, V) → Hom(K, V) → Ext(A, V)`.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264, Ch. I and
  IV: the universal extension and its universal property.

## What this file does (round M-CRYS 6F, §§3–8)

Round 6D deduced Messing's universal property from representability, but only under the
blanket rigidity hypothesis

```text
VectorExtensionHomRigidityLocallyFree U  :  Hom(U.E, V) = 0 for every locally free V,
```

which is essentially the conclusion in disguise.  This file removes it.  The chain is
the one requested by the round-6F brief:

1. §3 `isoByLF_pushout_of_hom`, `extVecMapLF_kerVectorGroupHomLF`: *any* morphism of
   extensions `f : U → Z` over `A` identifies `Z` with the pushout of `U` along the
   induced map of kernels — via the pushout universal property and the **proved** short
   five lemma of `RequestProject/Crystalline/VectorExtensionShortFive.lean`.
2. §4 `kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree`: hence two morphisms
   `f, g : U → Z` have equal classes in `ExtVecClassLF A V`, and the **injectivity**
   half of `ExtVecRepresentationLocallyFree` forces the induced kernel maps to agree.
   No rigidity is used.
3. §5 `diffHom`: the actual difference morphism `d = f⁻¹ · g : U.E → V`, constructed
   from the group law of the target and the kernel universal property (it is the actual
   torsor difference of the two points `f, g` of `Z.E`), together with
   `inclK_comp_diffHom` : `d ∘ i_K = 0` once the kernel maps agree.
4. §6 `descendHom_of_trivial_on_kernel`: a homomorphism `d : E → V` killing `K`
   descends **uniquely** through the actual fppf quotient map `E → A`, giving an actual
   `dbar : A → V` with `d = proj ≫ dbar`; the invariance on `E ×_A E` is the torsor
   difference of round 6E, and the descent is the fppf morphism descent proved in
   `RequestProject/Verified/FppfMorphismDescent.lean`.  `isMonHom_descendedHom` shows
   `dbar` is again a homomorphism of group schemes.
5. §7 `AbelianToLocallyFreeVectorGroupHomZero`: the *smallest* remaining classical
   input, `Hom(A, V) = 0` for the actual `A` and the actual locally free vector groups
   `V`.  It is **not** `Hom(E, V) = 0`; see
   `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md`.
6. §8 `hom_unique_of_extVecRepresentationLocallyFree` and
   `isUniversal_of_extVecRepresentationLocallyFree'`: representability plus
   `Hom(A, V) = 0` give Messing's universal property.  Neither
   `VectorExtensionHomRigidityLocallyFree` nor `LocallyFreeVectorGroupsAreFree`
   appears.
7. §10 `MazurMessingRepresentabilityTheoremLocallyFree'`: the corrected remaining
   classical boundary — existence of a representing locally free extension — with the
   proved payoff `messingUniversalVectorExtensionExists_of_representabilityLocallyFree'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A : CommGroupSchemeOver S} {K V : LocallyFreeVectorGroup S}

/-! ## 3. Every morphism of extensions identifies its target with the pushout -/

/-- **A morphism of extensions identifies its target with the pushout along the induced
map of kernels** (proved, Mazur–Messing I).

If `f : U.E → Z.E` is a homomorphism over `A`, and `φ_f : K → V` is the map it induces
on the identified kernels, then the pushout `φ_{f*}U` (which exists by the pushout
hypothesis) is isomorphic, as an extension of `A` by `V`, to `Z`.

This is the bridge from an arbitrary morphism of extensions to the classifying map; it
uses the pushout universal property and the **proved** short five lemma. -/
theorem isoByLF_pushout_of_hom (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} {Z : VectorExtensionByGroup A V}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    IsoByLF (H.pushoutObj (kerVectorGroupHomLF f hf) U) Z := by
  obtain ⟨v, ⟨hv, -⟩, -⟩ :=
    (H.isExtensionPushoutLF_pushoutHom (kerVectorGroupHomLF f hf) U).2 V V.idHom Z f
      ((isMorphismOverLF_kerVectorGroupHomLF f hf).congr_hom
        (GroupSchemeHomOver.comp_id _).symm)
  haveI := isIso_of_isMorphismOverLF_id v hv
  exact ⟨v, hv, inferInstance⟩

/-- **The classifying map of a morphism of extensions** (proved): pushing `U` forward
along the kernel map induced by `f` returns the class of the target `Z`. -/
theorem extVecMapLF_kerVectorGroupHomLF
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} {Z : VectorExtensionByGroup A V}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    extVecMapLF H (kerVectorGroupHomLF f hf) (extClassLF U) = extClassLF Z :=
  extClassLF_eq_iff.2 (isoByLF_pushout_of_hom H f hf)

/-- A morphism out of the fixed extension identifies its target with the
chosen fixed-source pushout along the induced kernel map.  This is the
fixed-source counterpart of `isoByLF_pushout_of_hom`; it needs no pushouts of
extensions other than `U`. -/
theorem isoByLF_fixedPushout_of_hom
    {U : VectorExtensionByGroup A K} (H : ExtVecRepresentationFromExtension U)
    {Z : VectorExtensionByGroup A V}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    IsoByLF (H.pushoutObj V (kerVectorGroupHomLF f hf)) Z := by
  obtain ⟨v, ⟨hv, -⟩, -⟩ :=
    (H.isExtensionPushout V (kerVectorGroupHomLF f hf)).2 V V.idHom Z f
      ((isMorphismOverLF_kerVectorGroupHomLF f hf).congr_hom
        (GroupSchemeHomOver.comp_id _).symm)
  haveI := isIso_of_isMorphismOverLF_id v hv
  exact ⟨v, hv, inferInstance⟩

/-- The chosen fixed-source pushout along the kernel map induced by a
morphism has the class of its target. -/
theorem extClassLF_fixedPushout_kerVectorGroupHomLF
    {U : VectorExtensionByGroup A K} (H : ExtVecRepresentationFromExtension U)
    {Z : VectorExtensionByGroup A V}
    (f : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f] (hf : f ≫ Z.proj = U.proj) :
    extClassLF (H.pushoutObj V (kerVectorGroupHomLF f hf)) = extClassLF Z :=
  extClassLF_eq_iff.2 (isoByLF_fixedPushout_of_hom H f hf)

/-! ## 4. Injectivity of the representation forces the kernel maps to agree -/

/-- **Two morphisms of extensions out of a representing extension induce the same map
of kernels** (proved).

Both induced maps classify the same extension `Z`, and the representation
`Hom(K, V) ≃ Ext(A, V)` is injective; hence they are equal.  This uses the actual
injectivity half of `ExtVecRepresentationLocallyFree` and **no** rigidity hypothesis. -/
theorem kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree
    {H : VectorExtensionPushoutRepresentabilityLocallyFree A}
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    {Z : VectorExtensionByGroup A V} (f g : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f]
    [IsMonHom g] (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) :
    kerVectorGroupHomLF f hf = kerVectorGroupHomLF g hg :=
  (hrep V).1 <| by
    show extVecMapLF H (kerVectorGroupHomLF f hf) (extClassLF U)
        = extVecMapLF H (kerVectorGroupHomLF g hg) (extClassLF U)
    rw [extVecMapLF_kerVectorGroupHomLF H f hf, extVecMapLF_kerVectorGroupHomLF H g hg]

/-- Injectivity of the fixed-source representation forces two morphisms out
of `U` and over `A` to induce the same map on their identified kernels. -/
theorem kerVectorGroupHomLF_eq_of_extVecRepresentationFromExtension
    {U : VectorExtensionByGroup A K} (H : ExtVecRepresentationFromExtension U)
    {Z : VectorExtensionByGroup A V} (f g : U.E.overObj ⟶ Z.E.overObj)
    [IsMonHom f] [IsMonHom g] (hf : f ≫ Z.proj = U.proj)
    (hg : g ≫ Z.proj = U.proj) :
    kerVectorGroupHomLF f hf = kerVectorGroupHomLF g hg :=
  (H.bijective V).1 <| by
    change extClassLF (H.pushoutObj V (kerVectorGroupHomLF f hf)) =
      extClassLF (H.pushoutObj V (kerVectorGroupHomLF g hg))
    rw [extClassLF_fixedPushout_kerVectorGroupHomLF H f hf,
      extClassLF_fixedPushout_kerVectorGroupHomLF H g hg]

/-! ## 5. The difference of two morphisms of extensions -/

/-- **A morphism into a locally free vector group is a homomorphism as soon as its
composite with the identified kernel inclusion is** (proved, from the monomorphy and
the homomorphy of `i_V : V → Z.E`). -/
theorem isMonHom_of_comp_inclK {W : CommGroupSchemeOver S} {Z : VectorExtensionByGroup A V}
    (g : W.overObj ⟶ V.toGroup.overObj) (h : IsMonHom (g ≫ Z.inclK)) : IsMonHom g := by
  constructor
  · rw [← cancel_mono Z.inclK, Category.assoc, h.one_hom, IsMonHom.one_hom Z.inclK]
  · rw [← cancel_mono Z.inclK, Category.assoc, h.mul_hom, Category.assoc,
      IsMonHom.mul_hom Z.inclK, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The difference of two morphisms of extensions over `A`**, as an actual morphism
of group schemes `U.E → V`.

Two homomorphisms `f, g : U.E → Z.E` over `A` are two points of `Z.E` lying over the
same point of `A`, so their actual torsor difference (round 6E,
`VectorExtensionByGroup.torsorDiff`) is an actual morphism `d : U.E → V` with
`f · i_V(d) = g`.  Nothing here is pointwise subtraction of set-theoretic maps: `d` is
produced by the actual group law of `Z.E` and the actual kernel universal property. -/
def diffHom {U : VectorExtensionByGroup A K} (Z : VectorExtensionByGroup A V)
    (f g : U.E.overObj ⟶ Z.E.overObj) (hf : f ≫ Z.proj = U.proj)
    (hg : g ≫ Z.proj = U.proj) : U.E.overObj ⟶ V.toGroup.overObj :=
  Z.torsorDiff (hf.trans hg.symm)

/-- The defining property of the difference: `d ∘ i_V = f⁻¹ · g`. -/
@[simp] theorem diffHom_comp_inclK {U : VectorExtensionByGroup A K}
    (Z : VectorExtensionByGroup A V) (f g : U.E.overObj ⟶ Z.E.overObj)
    (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) :
    diffHom Z f g hf hg ≫ Z.inclK = f⁻¹ * g :=
  Z.torsorDiff_comp_inclK _

/-- The multiplicative form of the defining property: `f · i_V(d) = g`. -/
theorem mul_diffHom_comp_inclK {U : VectorExtensionByGroup A K}
    (Z : VectorExtensionByGroup A V) (f g : U.E.overObj ⟶ Z.E.overObj)
    (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) :
    f * (diffHom Z f g hf hg ≫ Z.inclK) = g :=
  Z.mul_torsorDiff_comp_inclK _

/-- **The difference of two homomorphisms of extensions is a homomorphism** (proved). -/
instance isMonHom_diffHom {U : VectorExtensionByGroup A K}
    (Z : VectorExtensionByGroup A V) (f g : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f]
    [IsMonHom g] (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) :
    IsMonHom (diffHom Z f g hf hg) := by
  refine isMonHom_of_comp_inclK (Z := Z) _ ?_
  rw [diffHom_comp_inclK]
  haveI : IsMonHom f⁻¹ := by rw [Hom.inv_def]; infer_instance
  exact isMonHom_mul f⁻¹ g

/-- **The difference kills the kernel when the two morphisms induce the same map of
kernels** (proved).  This is step 2 of the round-6F argument: `d|_K = 0`. -/
theorem inclK_comp_diffHom {U : VectorExtensionByGroup A K}
    (Z : VectorExtensionByGroup A V) (f g : U.E.overObj ⟶ Z.E.overObj) [IsMonHom f]
    [IsMonHom g] (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj)
    (hker : kerVectorGroupHomLF f hf = kerVectorGroupHomLF g hg) :
    U.inclK ≫ diffHom Z f g hf hg = 1 := by
  have hfK : U.inclK ≫ f = (kerVectorGroupHomLF f hf).overHom ≫ Z.inclK :=
    (isMorphismOverLF_kerVectorGroupHomLF f hf).inclK_comp
  have hgK : U.inclK ≫ g = (kerVectorGroupHomLF g hg).overHom ≫ Z.inclK :=
    (isMorphismOverLF_kerVectorGroupHomLF g hg).inclK_comp
  refine (cancel_mono Z.inclK).1 ?_
  rw [Category.assoc, diffHom_comp_inclK, MonObj.comp_mul, GrpObj.comp_inv, hfK, hgK,
    hker, inv_mul_cancel, MonObj.one_comp]

/-! ## 6. Descent of a homomorphism trivial on the kernel through `E → A` -/

/-- **A homomorphism `E → V` trivial on the kernel is invariant on `E ×_A E`** (proved
from the torsor difference of round 6E): it takes equal values on any two points of `E`
with the same image in `A`. -/
theorem comp_eq_of_proj_eq_of_inclK_comp_eq_one (X : VectorExtensionByGroup A K)
    (d : X.E.overObj ⟶ V.toGroup.overObj) [IsMonHom d] (hd : X.inclK ≫ d = 1)
    {T : Over S} (p₁ p₂ : T ⟶ X.E.overObj) (h : p₁ ≫ X.proj = p₂ ≫ X.proj) :
    p₁ ≫ d = p₂ ≫ d := by
  have hp₂ : p₁ * (X.torsorDiff h ≫ X.inclK) = p₂ := X.mul_torsorDiff_comp_inclK h
  rw [← hp₂, MonObj.mul_comp, Category.assoc, hd, MonObj.comp_one, mul_one]

/-- **Descent of the difference through the quotient `E → A`** (proved).

If `d : E → V` is a homomorphism of group schemes whose restriction to the kernel `K`
is zero, then `d` descends **uniquely** through the actual fppf quotient map
`proj : E → A` of the extension: there is a unique `dbar : A → V` with
`proj ≫ dbar = d`.

The cover is the actual projection of the extension, which is an actual fppf cover by
the fppf exactness of a Messing extension; the invariance on `E ×_A E` is the torsor
description `e₂ = e₁ + k` together with `d(k) = 0`; the descent itself is
`VasiuICM.FpqcDescent.exists_descent_of_fppf`.  No affineness and no quasi-compactness
is assumed. -/
theorem descendHom_of_trivial_on_kernel (X : VectorExtensionByGroup A K)
    (d : X.E.overObj ⟶ V.toGroup.overObj) [IsMonHom d] (hd : X.inclK ≫ d = 1) :
    ∃! dbar : A.overObj ⟶ V.toGroup.overObj, X.proj ≫ dbar = d :=
  X.isOverCoverFppf_proj.descend d
    (fun p₁ p₂ h => comp_eq_of_proj_eq_of_inclK_comp_eq_one X d hd p₁ p₂ h)

/-- The descended morphism `dbar : A → V`. -/
def descendedHom (X : VectorExtensionByGroup A K) (d : X.E.overObj ⟶ V.toGroup.overObj)
    [IsMonHom d] (hd : X.inclK ≫ d = 1) : A.overObj ⟶ V.toGroup.overObj :=
  (descendHom_of_trivial_on_kernel X d hd).choose

@[simp] theorem proj_comp_descendedHom (X : VectorExtensionByGroup A K)
    (d : X.E.overObj ⟶ V.toGroup.overObj) [IsMonHom d] (hd : X.inclK ≫ d = 1) :
    X.proj ≫ descendedHom X d hd = d :=
  (descendHom_of_trivial_on_kernel X d hd).choose_spec.1

/-- **The descended morphism is again a homomorphism of group schemes** (proved).

Points of `A` lift to points of `E` after an actual fppf base change (`baseChange` of
the actual cover `E → A`), and both the unit and the multiplication may be checked
after such a cover because it is an epimorphism. -/
instance isMonHom_descendedHom (X : VectorExtensionByGroup A K)
    (d : X.E.overObj ⟶ V.toGroup.overObj) [IsMonHom d] (hd : X.inclK ≫ d = 1) :
    IsMonHom (descendedHom X d hd) := by
  set dbar := descendedHom X d hd with hdbar
  have hproj : X.proj ≫ dbar = d := proj_comp_descendedHom X d hd
  refine isMonHom_of_pointwise _ (fun {T} => ?_) (fun {T} a b => ?_)
  · have h1 : (1 : T ⟶ X.E.overObj) ≫ X.proj = (1 : T ⟶ A.overObj) := by
      rw [MonObj.one_comp]
    rw [← h1, Category.assoc, hproj, MonObj.one_comp]
  · -- lift `a` and then `b` along the actual fppf cover `E → A`
    obtain ⟨T₁, c₁, l₁, hc₁, hl₁⟩ := X.isOverCoverFppf_proj.baseChange a
    obtain ⟨T₂, c₂, l₂, hc₂, hl₂⟩ := X.isOverCoverFppf_proj.baseChange (c₁ ≫ b)
    have hcov : IsOverCoverFppf (c₂ ≫ c₁) := hc₂.comp hc₁
    refine hcov.eq_of_comp_eq ?_
    have ha : (c₂ ≫ l₁) ≫ X.proj = (c₂ ≫ c₁) ≫ a := by
      rw [Category.assoc, hl₁, ← Category.assoc]
    have hb : l₂ ≫ X.proj = c₂ ≫ c₁ ≫ b := hl₂
    have hmul : ((c₂ ≫ l₁) * l₂) ≫ X.proj = (c₂ ≫ c₁) ≫ (a * b) := by
      rw [MonObj.mul_comp, ha, hb, MonObj.comp_mul]
      simp only [Category.assoc]
    have e1 : (c₂ ≫ l₁) ≫ d = (c₂ ≫ c₁) ≫ a ≫ dbar := by
      rw [← hproj, ← Category.assoc, ha]
      simp only [Category.assoc]
    have e2 : l₂ ≫ d = (c₂ ≫ c₁) ≫ b ≫ dbar := by
      rw [← hproj, ← Category.assoc, hb]
      simp only [Category.assoc]
    calc (c₂ ≫ c₁) ≫ (a * b) ≫ dbar
        = (((c₂ ≫ l₁) * l₂) ≫ X.proj) ≫ dbar := by
            rw [hmul]; simp only [Category.assoc]
      _ = ((c₂ ≫ l₁) * l₂) ≫ d := by rw [Category.assoc, hproj]
      _ = ((c₂ ≫ l₁) ≫ d) * (l₂ ≫ d) := by rw [MonObj.mul_comp]
      _ = ((c₂ ≫ c₁) ≫ a ≫ dbar) * ((c₂ ≫ c₁) ≫ b ≫ dbar) := by rw [e1, e2]
      _ = (c₂ ≫ c₁) ≫ ((a ≫ dbar) * (b ≫ dbar)) := by rw [MonObj.comp_mul]

/-! ## 7. The remaining classical input: `Hom(A, V) = 0` -/

/-- **The smallest remaining classical input of round 6F**: every homomorphism of group
schemes from `A` into a finite locally free vector group is zero.

For an abelian scheme `A` this is the standard rigidity statement (a morphism from a
proper scheme with geometrically connected fibres and a section into an affine — hence
separated, affine-over-the-base — group scheme is the constant zero morphism, because
`f_*O_A = O_S`).  See `ABELIAN_TO_VECTOR_GROUP_HOM_ZERO_AUDIT.md` for the audit of the
available material and for the exact classical citation.

It is deliberately indexed by the actual `A` and the actual locally free vector groups,
and it is **strictly weaker** than the blanket rigidity
`VectorExtensionHomRigidityLocallyFree` of round 6D, which asserts the vanishing of
`Hom(E, V)` for the total space `E` of the extension: the latter is (by §8) equivalent
to this statement *plus* the uniqueness conclusion. -/
def AbelianToLocallyFreeVectorGroupHomZero (A : CommGroupSchemeOver S) : Prop :=
  ∀ (V : LocallyFreeVectorGroup S) (h : A.overObj ⟶ V.toGroup.overObj), IsMonHom h → h = 1

/-- **From `Hom(A, V) = 0` to rigidity of the total space** (proved): a homomorphism
`E → V` which is trivial on the kernel is zero.  This is exactly the exactness of
`0 → Hom(A, V) → Hom(E, V) → Hom(K, V)` at `Hom(E, V)`, made effective by the descent
of §6. -/
theorem hom_eq_one_of_inclK_comp_eq_one (hAV : AbelianToLocallyFreeVectorGroupHomZero A)
    (X : VectorExtensionByGroup A K) (d : X.E.overObj ⟶ V.toGroup.overObj) [IsMonHom d]
    (hd : X.inclK ≫ d = 1) : d = 1 := by
  have h := proj_comp_descendedHom X d hd
  rw [hAV V (descendedHom X d hd) inferInstance, MonObj.comp_one] at h
  exact h.symm

/-! ## 8. Uniqueness of morphisms, and universality, without blanket rigidity -/

/-- **Uniqueness of morphisms of extensions out of a representing extension** (proved),
with **no** `VectorExtensionHomRigidityLocallyFree`.

Given the pushout hypothesis, the representability of the classifying functor by `U`,
and the classical input `Hom(A, V) = 0`, any two homomorphisms `U.E → Z.E` over `A`
coincide.  The proof is exactly the chain of §§3–7: equal kernel maps (§4), difference
morphism (§5), descent (§6), `Hom(A, V) = 0` (§7). -/
theorem hom_unique_of_extVecRepresentationLocallyFree
    {H : VectorExtensionPushoutRepresentabilityLocallyFree A}
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) (Z : VectorExtensionByGroup A V)
    {f g : U.E.overObj ⟶ Z.E.overObj} (hfmon : IsMonHom f) (hgmon : IsMonHom g)
    (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) : f = g := by
  haveI := hfmon; haveI := hgmon
  have hker := kerVectorGroupHomLF_eq_of_extVecRepresentationLocallyFree hrep f g hf hg
  have hd : U.inclK ≫ diffHom Z f g hf hg = 1 := inclK_comp_diffHom Z f g hf hg hker
  have hzero : diffHom Z f g hf hg = 1 :=
    hom_eq_one_of_inclK_comp_eq_one hAV U (diffHom Z f g hf hg) hd
  have := mul_diffHom_comp_inclK Z f g hf hg
  rw [hzero, MonObj.one_comp, mul_one] at this
  exact this

/-- **(B′) A representing extension is a universal Messing vector extension** (proved),
*without* `LocallyFreeVectorGroupsAreFree` and *without*
`VectorExtensionHomRigidityLocallyFree`.

This is the round-6F replacement of `isUniversal_of_extVecRepresentationLocallyFree`:
the only inputs are the pushout hypothesis (discharged in round 6E from the contracted
product), the representability of the classifying functor by `U`, and the classical
statement `Hom(A, V) = 0`. -/
theorem isUniversal_of_extVecRepresentationLocallyFree'
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K} (hrep : ExtVecRepresentationLocallyFree H U)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension := by
  intro Y
  let W : LocallyFreeVectorGroup S := ⟨Y.ker, Y.ker_isVectorGroupLocally⟩
  let Z : VectorExtensionByGroup A W := ⟨Y, GroupSchemeIsoOver.refl _⟩
  obtain ⟨φ, hφ⟩ := (hrep W).2 (extClassLF Z)
  obtain ⟨w, hw, hwi⟩ := extClassLF_eq_iff.1 hφ
  have hu := H.isExtensionPushoutLF_pushoutHom φ U
  have hmor : IsMorphismOverLF φ U Z (H.pushoutHom φ U ≫ w) :=
    (hu.1.comp hw).congr_hom (GroupSchemeHomOver.comp_id φ)
  refine ⟨H.pushoutHom φ U ≫ w, ⟨hmor.isMonHom, hmor.over_A⟩, ?_⟩
  rintro f ⟨hfmon, hfA⟩
  exact hom_unique_of_extVecRepresentationLocallyFree hrep hAV Z hfmon hmor.isMonHom hfA
    hmor.over_A

/-- **Uniqueness from representability by pushouts of the fixed extension.**

The difference-descent proof only needs injectivity of the classifier built
from pushouts of `U`; no contracted product of an unrelated extension occurs. -/
theorem hom_unique_of_extVecRepresentationFromExtension
    {U : VectorExtensionByGroup A K} (H : ExtVecRepresentationFromExtension U)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A)
    (Z : VectorExtensionByGroup A V) {f g : U.E.overObj ⟶ Z.E.overObj}
    (hfmon : IsMonHom f) (hgmon : IsMonHom g)
    (hf : f ≫ Z.proj = U.proj) (hg : g ≫ Z.proj = U.proj) : f = g := by
  haveI := hfmon
  haveI := hgmon
  have hker :=
    kerVectorGroupHomLF_eq_of_extVecRepresentationFromExtension H f g hf hg
  have hd : U.inclK ≫ diffHom Z f g hf hg = 1 :=
    inclK_comp_diffHom Z f g hf hg hker
  have hzero : diffHom Z f g hf hg = 1 :=
    hom_eq_one_of_inclK_comp_eq_one hAV U (diffHom Z f g hf hg) hd
  have hmul := mul_diffHom_comp_inclK Z f g hf hg
  rw [hzero, MonObj.one_comp, mul_one] at hmul
  exact hmul

/-- **A fixed-extension representation is enough for universality.**

This is the narrowed Mazur--Messing implication used by coherent base change.
Surjectivity says that every target extension is the pushout of `U`; the
difference-descent argument gives uniqueness from `Hom(A,V)=0`.  Pushouts of
other source extensions are not assumed. -/
theorem isUniversal_of_extVecRepresentationFromExtension
    {U : VectorExtensionByGroup A K} (H : ExtVecRepresentationFromExtension U)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension := by
  intro Y
  let W : LocallyFreeVectorGroup S := ⟨Y.ker, Y.ker_isVectorGroupLocally⟩
  let Z : VectorExtensionByGroup A W := ⟨Y, GroupSchemeIsoOver.refl _⟩
  obtain ⟨φ, hφ⟩ := (H.bijective W).2 (extClassLF Z)
  change extClassLF (H.pushoutObj W φ) = extClassLF Z at hφ
  obtain ⟨w, hw, -⟩ := extClassLF_eq_iff.1 hφ
  have hu := H.isExtensionPushout W φ
  have hmor : IsMorphismOverLF φ U Z (H.pushoutHom W φ ≫ w) :=
    (hu.1.comp hw).congr_hom (GroupSchemeHomOver.comp_id φ)
  refine ⟨H.pushoutHom W φ ≫ w, ⟨hmor.isMonHom, hmor.over_A⟩, ?_⟩
  rintro f ⟨hfmon, hfA⟩
  exact hom_unique_of_extVecRepresentationFromExtension H hAV Z hfmon
    hmor.isMonHom hfA hmor.over_A

/-! ## 10. The corrected remaining classical boundary -/

/-- **The corrected remaining classical theorem of Mazur–Messing** (round 6F).

There is a finite **locally free** vector group `K` over `S` and an extension `U` of `A`
by `K` representing the classifying functor `V ↦ Ext(A, V)` on the locally free
category — given that pushouts of vector extensions exist (round 6E).

Compared with round 6D's `MazurMessingRepresentabilityTheoremLocallyFree` the rigidity
clause `VectorExtensionHomRigidityLocallyFree` is **gone**: it is not needed, by §8. -/
def MazurMessingRepresentabilityTheoremLocallyFree' (A : CommGroupSchemeOver S) : Prop :=
  ∃ (H : VectorExtensionPushoutRepresentabilityLocallyFree A) (K : LocallyFreeVectorGroup S)
    (U : VectorExtensionByGroup A K), ExtVecRepresentationLocallyFree H U

/-- **The payoff** (proved): the corrected representability theorem, together with the
classical statement `Hom(A, V) = 0`, gives the existence of a universal Messing vector
extension of `A`.  No global-freeness bridge and no blanket rigidity is used. -/
theorem messingUniversalVectorExtensionExists_of_representabilityLocallyFree'
    (h : MazurMessingRepresentabilityTheoremLocallyFree' A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    MessingUniversalVectorExtensionExistsStatement A := by
  obtain ⟨H, K, U, hrep⟩ := h
  exact ⟨U.toMessingVectorExtension, isUniversal_of_extVecRepresentationLocallyFree' H hrep hAV⟩

/-- **The round-6D boundary implies the round-6F one** (proved): dropping the rigidity
clause genuinely weakens the statement, and nothing is lost. -/
theorem MazurMessingRepresentabilityTheoremLocallyFree.to_6F
    (h : MazurMessingRepresentabilityTheoremLocallyFree A) :
    MazurMessingRepresentabilityTheoremLocallyFree' A := by
  obtain ⟨H, K, U, hrep, -⟩ := h
  exact ⟨H, K, U, hrep⟩

/-! ## 11. The converse, with clearly separated dependencies

The converse direction (a universal extension represents the classifying functor) is
`extVecRepresentationLocallyFree_of_isUniversal` of round 6D; its short five hypothesis
is now discharged by the theorem of
`RequestProject/Crystalline/VectorExtensionShortFive.lean`, so the converse needs *only*
the pushout hypothesis.  In particular `Hom(A, V) = 0` is used by the forward direction
only, and the short five lemma is used by both, as a theorem. -/

/-- **Converse** (proved, with the short five lemma discharged): a universal Messing
vector extension whose kernel is identified with `K` represents the classifying functor
on the locally free category.  The only hypothesis is the pushout one. -/
theorem extVecRepresentationLocallyFree_of_isUniversal'
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    {U : VectorExtensionByGroup A K}
    (hU : IsUniversalMessingVectorExtension U.toMessingVectorExtension) :
    ExtVecRepresentationLocallyFree H U :=
  extVecRepresentationLocallyFree_of_isUniversal H (extensionShortFiveLemmaLocallyFree A) U hU

/-- **Both directions at once** (proved): given the pushout hypothesis and
`Hom(A, V) = 0`, an extension of `A` by a locally free vector group is universal in
Messing's sense **iff** it represents the classifying functor. -/
theorem isUniversal_iff_extVecRepresentationLocallyFree
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) (U : VectorExtensionByGroup A K) :
    IsUniversalMessingVectorExtension U.toMessingVectorExtension
      ↔ ExtVecRepresentationLocallyFree H U :=
  ⟨fun hU => extVecRepresentationLocallyFree_of_isUniversal' H hU,
    fun hrep => isUniversal_of_extVecRepresentationLocallyFree' H hrep hAV⟩

end Messing
end Dieudonne
end Va3

end
