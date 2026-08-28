import RequestProject.Crystalline.GroupSchemeFibreProduct
import RequestProject.Crystalline.OverSchemeFppfDescent
import RequestProject.Crystalline.SplitVectorExtensionsPushout

/-!
# Pullback of a vector extension along a homomorphism of the base group scheme

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: besides the pushout `φ_*X` along a homomorphism
  `φ : K → V` of the kernel, an extension `0 → K → E → A → 0` may be **pulled
  back** along a homomorphism `f : B → A` of the base; the total space of `f^*X`
  is the fibre product `B ×_A E` and the kernel is unchanged.
* W. Messing, *The crystals associated to Barsotti–Tate groups, with applications
  to abelian schemes*, LNM 264, Ch. I: the projection `E → A` of a vector
  extension is an fppf `K`-torsor; a torsor is **trivialised by pulling it back
  along itself**, the section being the diagonal.  This is the standard reduction
  of the general contracted-product construction to the split case.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (the universal vector extension of an
  abelian scheme) is the eventual consumer.

## What this file proves

`CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4 lists two missing items for the general
(non-split) contracted product:

2. the pullback of an extension along a homomorphism of the base group scheme,
   and the fact that the pullback of `X` along its own projection `E → A` is
   *split* by the diagonal;
4. effectivity of the resulting descent datum along the fppf cover `E → A`.

Item 2 is what this file supplies, unconditionally and with no new hypothesis:

* `Va3.Dieudonne.Messing.MessingVectorExtension.pullbackAlong` — the actual
  pulled-back Messing vector extension `f^*X` of `B`, with total space the actual
  fibre product `B ×_A E` of
  `RequestProject/Crystalline/GroupSchemeFibreProduct.lean`, projection the actual
  first projection (an fppf cover, being a base change of `E → A`), and kernel
  the *same* group scheme with inclusion `k ↦ (0, k)`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackAlong` — the same for an
  extension with an identified locally free kernel.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalSplitting` — the pullback
  of `X` along its own projection is split by the diagonal `e ↦ (e, e)`; hence
  `pullbackAlongProj_isSplit`.
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.contractedProductQuotient_pullbackAlongProj`
  — consequently the contracted-product quotient of the pulled-back extension
  exists unconditionally, for every homomorphism `φ : K → V`, together with its
  auxiliary fppf inputs; and
  `Va3.Dieudonne.Messing.vectorExtensionPushoutLF_pullbackAlongProj` — the
  pushout of the pulled-back extension along `φ` exists as an actual extension.

The pullback is also shown to be functorial, which gives the contravariance of
`Ext(−, K)` in the base group scheme and a sharpening of the splitting above:

* `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackMap`,
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong` — a
  morphism, resp. an isomorphism, of extensions of `A` induces one of the
  pullbacks;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF` — hence the actual
  map `f^* : Ext(A, K) → Ext(B, K)` on isomorphism classes;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.diagonalHomSplitting` and
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.extClassLF_pullbackAlongProj` —
  the diagonal is a *homomorphic* splitting, so the class of `X` in `Ext(E, K)`
  after pulling back along its own projection is the zero class;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_proj_extClassLF` —
  the same statement written with the pullback map.

Finally the pullback is shown to be functorial in the *composition* of base
homomorphisms, which produces the descent datum of item 3 of the §4 plan:

* `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackCompHom` and
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.pullbackCompInv` — the two
  mutually inverse comparison morphisms `C ×_A E ≅ C ×_B (B ×_A E)`;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_comp` —
  `(g ≫ f)^*X ≅ g^*(f^*X)` as extensions with kernel `K`;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_congr` —
  pulling back along equal homomorphisms gives isomorphic extensions;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_descentDatum` — the two
  pullbacks of `proj^*X` to `E ×_A E` along the two projections of the fppf
  cover `E → A` are isomorphic: the descent datum of the trivialisation;
* `Va3.Dieudonne.Messing.VectorExtensionByGroup.isoByLF_pullbackAlong_id`,
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_id` and
  `Va3.Dieudonne.Messing.VectorExtensionByGroup.extPullbackLF_comp` — the unit
  and composition laws, i.e. `Ext(−, K)` is an actual contravariant functor on
  homomorphisms of the base group scheme.

What is *not* claimed: the general input
`Va3.Dieudonne.Messing.ContractedProductQuotients` for `A` itself.  Passing from
the fppf-local statement proved here to `A` is exactly the effectivity of fppf
descent for affine morphisms (Stacks 0246/02L5), which the pinned Mathlib does
not provide; see `MATHLIB_GAPS.md`.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {S : Scheme.{u}} {A B : CommGroupSchemeOver S}

/-! ## 1. The pulled-back Messing extension -/

namespace MessingVectorExtension

/-- The trivial homomorphism from the kernel of an extension to the new base
group scheme is a homomorphism of group objects; it is the first component of
the kernel inclusion of the pulled-back extension. -/
instance isMonHom_one_ker_toBase (X : MessingVectorExtension A) (B : CommGroupSchemeOver S) :
    IsMonHom (1 : X.ker.overObj ⟶ B.overObj) :=
  inferInstanceAs (IsMonHom (toUnit _ ≫ η[B.overObj]))

variable (X : MessingVectorExtension A) (f : B.overObj ⟶ A.overObj) [IsMonHom f]

/-- The kernel inclusion of the pulled-back extension, `k ↦ (0, i k)`. -/
def pullbackIncl : X.ker.overObj ⟶ CommGroupSchemeOver.fibProdOver f X.proj :=
  CommGroupSchemeOver.fibProdLift f X.proj 1 X.incl (by
    rw [MonObj.one_comp, X.comp_trivial])

instance isMonHom_pullbackIncl : IsMonHom (X.pullbackIncl f) :=
  CommGroupSchemeOver.fibProdLift_isMonHom (G := X.ker) f X.proj 1 X.incl _

@[simp] lemma pullbackIncl_comp_fst :
    X.pullbackIncl f ≫ CommGroupSchemeOver.fibProdFst f X.proj = 1 :=
  CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

@[simp] lemma pullbackIncl_comp_snd :
    X.pullbackIncl f ≫ CommGroupSchemeOver.fibProdSnd f X.proj = X.incl :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

/-- **The pullback `f^*X` of a Messing vector extension along a homomorphism
`f : B → A` of the base group scheme** (Mazur–Messing, LNM 370, Ch. I).

The total space is the actual fibre product `B ×_A E`, the projection is the
actual first projection — an fppf cover, being the base change of the fppf cover
`E → A` — and the kernel is the same vector group, included by `k ↦ (0, k)`. -/
def pullbackAlong : MessingVectorExtension B where
  E := CommGroupSchemeOver.fibProd f X.proj
  ker := X.ker
  ker_vec := X.ker_vec
  incl := X.pullbackIncl f
  incl_isMonHom := X.isMonHom_pullbackIncl f
  proj := CommGroupSchemeOver.fibProdFst f X.proj
  proj_isMonHom := inferInstance
  comp_trivial := X.pullbackIncl_comp_fst f
  proj_epi :=
    IsOverCoverFppf.epi
      ⟨CommGroupSchemeOver.flat_fibProdFst f X.proj X.proj_flat,
        CommGroupSchemeOver.surjective_fibProdFst f X.proj X.proj_surjective,
        CommGroupSchemeOver.lfp_fibProdFst f X.proj X.proj_locallyOfFinitePresentation⟩
  incl_isKernel := by
    intro Z h hh
    have hE : (h ≫ CommGroupSchemeOver.fibProdSnd f X.proj) ≫ X.proj = 1 := by
      rw [Category.assoc, ← CommGroupSchemeOver.fibProdFst_comp_base, ← Category.assoc, hh,
        MonObj.one_comp]
    obtain ⟨g, hg, hgu⟩ := X.incl_isKernel (h ≫ CommGroupSchemeOver.fibProdSnd f X.proj) hE
    refine ⟨g, ?_, ?_⟩
    · refine CommGroupSchemeOver.fibProd_hom_ext' f X.proj ?_ ?_
      · rw [Category.assoc, X.pullbackIncl_comp_fst f, hh, MonObj.comp_one]
      · rw [Category.assoc, X.pullbackIncl_comp_snd f, hg]
    · intro y hy
      refine hgu y ?_
      rw [← hy, Category.assoc, X.pullbackIncl_comp_snd f]
  proj_flat := CommGroupSchemeOver.flat_fibProdFst f X.proj X.proj_flat
  proj_surjective := CommGroupSchemeOver.surjective_fibProdFst f X.proj X.proj_surjective
  proj_locallyOfFinitePresentation :=
    CommGroupSchemeOver.lfp_fibProdFst f X.proj X.proj_locallyOfFinitePresentation

@[simp] lemma pullbackAlong_E : (X.pullbackAlong f).E = CommGroupSchemeOver.fibProd f X.proj := rfl

@[simp] lemma pullbackAlong_ker : (X.pullbackAlong f).ker = X.ker := rfl

@[simp] lemma pullbackAlong_proj :
    (X.pullbackAlong f).proj = CommGroupSchemeOver.fibProdFst f X.proj := rfl

@[simp] lemma pullbackAlong_incl : (X.pullbackAlong f).incl = X.pullbackIncl f := rfl

/-- **The canonical morphism `f^*X → X` covering `f`**: the second projection of
the fibre product (Mazur–Messing, LNM 370, Ch. I). -/
def pullbackHom : (X.pullbackAlong f).E.overObj ⟶ X.E.overObj :=
  CommGroupSchemeOver.fibProdSnd f X.proj

instance isMonHom_pullbackHom : IsMonHom (X.pullbackHom f) :=
  CommGroupSchemeOver.isMonHom_fibProdSnd f X.proj

/-- **The canonical morphism covers `f`**: the square
`f^*E → E`, `f^*E → B → A` commutes. -/
lemma pullbackHom_comp_proj :
    X.pullbackHom f ≫ X.proj = (X.pullbackAlong f).proj ≫ f :=
  (CommGroupSchemeOver.fibProdFst_comp_base f X.proj).symm

/-- **The canonical morphism is the identity on kernels**: the kernel of `f^*X`
is the kernel of `X`, and the canonical morphism restricts to its identity. -/
lemma pullbackIncl_comp_pullbackHom :
    (X.pullbackAlong f).incl ≫ X.pullbackHom f = X.incl :=
  X.pullbackIncl_comp_snd f

/-- **The universal property of the pullback extension**: an `S`-scheme mapping
to `B` and to `E` compatibly over `A` maps uniquely to `f^*E`. -/
theorem pullbackAlong_universal {Y : Over S} (p : Y ⟶ B.overObj) (u : Y ⟶ X.E.overObj)
    (h : u ≫ X.proj = p ≫ f) :
    ∃! w : Y ⟶ (X.pullbackAlong f).E.overObj,
      w ≫ (X.pullbackAlong f).proj = p ∧ w ≫ X.pullbackHom f = u := by
  refine ⟨CommGroupSchemeOver.fibProdLift f X.proj p u h.symm, ⟨?_, ?_⟩, ?_⟩
  · exact CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _
  · exact CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _
  · rintro w ⟨hw₁, hw₂⟩
    refine CommGroupSchemeOver.fibProd_hom_ext' f X.proj ?_ ?_
    · rw [CommGroupSchemeOver.fibProdLift_comp_fst]
      exact hw₁
    · rw [CommGroupSchemeOver.fibProdLift_comp_snd]
      exact hw₂

/-- The comparison morphism of the universal property is a homomorphism of group
schemes as soon as both of its components are. -/
theorem isMonHom_pullbackAlong_universal {G : CommGroupSchemeOver S}
    (p : G.overObj ⟶ B.overObj) (u : G.overObj ⟶ X.E.overObj) (h : u ≫ X.proj = p ≫ f)
    [IsMonHom p] [IsMonHom u] :
    IsMonHom (CommGroupSchemeOver.fibProdLift f X.proj p u h.symm) :=
  CommGroupSchemeOver.fibProdLift_isMonHom (G := G) f X.proj p u _

end MessingVectorExtension

/-! ## 2. The pullback of an extension with an identified locally free kernel -/

namespace VectorExtensionByGroup

variable {K V : LocallyFreeVectorGroup S}

/-- **The pullback `f^*X` of a vector extension with identified kernel `K`**: the
kernel identification is untouched, since the pulled-back extension has the same
kernel group scheme (Mazur–Messing, LNM 370, Ch. I). -/
def pullbackAlong (X : VectorExtensionByGroup A K) (f : B.overObj ⟶ A.overObj) [IsMonHom f] :
    VectorExtensionByGroup B K where
  toMessingVectorExtension := X.toMessingVectorExtension.pullbackAlong f
  kerIso := X.kerIso

@[simp] lemma pullbackAlong_E (X : VectorExtensionByGroup A K) (f : B.overObj ⟶ A.overObj)
    [IsMonHom f] : (X.pullbackAlong f).E = CommGroupSchemeOver.fibProd f X.proj := rfl

@[simp] lemma pullbackAlong_proj (X : VectorExtensionByGroup A K) (f : B.overObj ⟶ A.overObj)
    [IsMonHom f] : (X.pullbackAlong f).proj = CommGroupSchemeOver.fibProdFst f X.proj := rfl

/-! ## 3. The diagonal splits the pullback along the projection -/

variable (X : VectorExtensionByGroup A K)

/-- **The diagonal `e ↦ (e, e)`** of the fibre product `E ×_A E`, i.e. the
canonical section of the pullback of `X` along its own projection. -/
def diagonalSection : X.E.overObj ⟶ (X.pullbackAlong X.proj).E.overObj :=
  CommGroupSchemeOver.fibProdLift X.proj X.proj (𝟙 X.E.overObj) (𝟙 X.E.overObj) rfl

/-- **The pullback of an extension along its own projection is split** (Messing,
LNM 264, Ch. I: an fppf torsor is trivialised by pulling it back along itself).

This is the local model of the general contracted-product construction: the
extension `X` of `A` becomes split after the fppf base change `E → A`. -/
def diagonalSplitting : (X.pullbackAlong X.proj).Splitting where
  sec := X.diagonalSection
  sec_comp_proj := by
    exact CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

/-- **Every vector extension is split after pulling it back along its own
projection.** -/
theorem pullbackAlongProj_isSplit : Nonempty (X.pullbackAlong X.proj).Splitting :=
  ⟨X.diagonalSplitting⟩

/-! ## 4. Consequences: the contracted product exists fppf-locally -/

/-- **The contracted-product quotient of the pulled-back extension exists
unconditionally**, for every homomorphism `φ : K → V` of locally free vector
groups, together with the auxiliary fppf inputs of round 6E.

This is the statement that the quotient of the prequotient by the antidiagonal
`K`-action exists *after the fppf base change `E → A`*; the general input
`ContractedProductQuotients A` needs, in addition, effectivity of descent along
that cover. -/
theorem contractedProductQuotient_pullbackAlongProj (φ : LocallyFreeVectorGroupHom K V) :
    ∃ D : ContractedProductQuotient (X.pullbackAlong X.proj) φ, D.Inputs :=
  ⟨X.diagonalSplitting.contractedProductQuotient φ, X.diagonalSplitting.inputs φ⟩


/-! ## 5. Functoriality: `Ext(−, K)` is contravariant in the base -/

/-- The morphism `B ×_A E → B ×_A E'` induced by a morphism `e : E → E'` of
extensions of `A` (Mazur–Messing, LNM 370, Ch. I: the pullback is a functor). -/
def pullbackMap (X Y : VectorExtensionByGroup A K) (f : B.overObj ⟶ A.overObj) [IsMonHom f]
    (e : X.E.overObj ⟶ Y.E.overObj) (he : e ≫ Y.proj = X.proj) :
    (X.pullbackAlong f).E.overObj ⟶ (Y.pullbackAlong f).E.overObj :=
  CommGroupSchemeOver.fibProdLift f Y.proj (CommGroupSchemeOver.fibProdFst f X.proj)
    (CommGroupSchemeOver.fibProdSnd f X.proj ≫ e) (by
      rw [Category.assoc, he]
      exact CommGroupSchemeOver.fibProdFst_comp_base f X.proj)

@[simp] lemma pullbackMap_comp_fst (X Y : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (e : X.E.overObj ⟶ Y.E.overObj)
    (he : e ≫ Y.proj = X.proj) :
    pullbackMap X Y f e he ≫ CommGroupSchemeOver.fibProdFst f Y.proj
      = CommGroupSchemeOver.fibProdFst f X.proj :=
  CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

@[simp] lemma pullbackMap_comp_snd (X Y : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (e : X.E.overObj ⟶ Y.E.overObj)
    (he : e ≫ Y.proj = X.proj) :
    pullbackMap X Y f e he ≫ CommGroupSchemeOver.fibProdSnd f Y.proj
      = CommGroupSchemeOver.fibProdSnd f X.proj ≫ e :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

instance isMonHom_pullbackMap (X Y : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (e : X.E.overObj ⟶ Y.E.overObj)
    (he : e ≫ Y.proj = X.proj) [IsMonHom e] : IsMonHom (pullbackMap X Y f e he) :=
  CommGroupSchemeOver.fibProdLift_isMonHom
    (G := CommGroupSchemeOver.fibProd f X.proj) f Y.proj _ _ _

/-- The induced map on total spaces lies over the identity of `B`. -/
lemma pullbackMap_over_base (X Y : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (e : X.E.overObj ⟶ Y.E.overObj)
    (he : e ≫ Y.proj = X.proj) :
    pullbackMap X Y f e he ≫ (Y.pullbackAlong f).proj = (X.pullbackAlong f).proj :=
  pullbackMap_comp_fst X Y f e he

/-- **The induced map of kernels is unchanged by pullback**: the kernels of `X`
and of `f^*X` are the same group scheme, and the induced maps agree. -/
lemma kerMap_pullbackMap (X Y : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (e : X.E.overObj ⟶ Y.E.overObj)
    (he : e ≫ Y.proj = X.proj) :
    (X.pullbackAlong f).toMessingVectorExtension.kerMap
        (Y.pullbackAlong f).toMessingVectorExtension (pullbackMap X Y f e he)
        (pullbackMap_over_base X Y f e he)
      = X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension e he := by
  refine MessingVectorExtension.kerMap_eq _ _ _ ?_
  refine CommGroupSchemeOver.fibProd_hom_ext' f Y.proj ?_ ?_
  · rw [Category.assoc, Category.assoc]
    show _ ≫ Y.toMessingVectorExtension.pullbackIncl f
        ≫ CommGroupSchemeOver.fibProdFst f Y.proj
      = _ ≫ pullbackMap X Y f e he ≫ CommGroupSchemeOver.fibProdFst f Y.proj
    rw [Y.toMessingVectorExtension.pullbackIncl_comp_fst f, MonObj.comp_one,
      pullbackMap_comp_fst]
    show (1 : X.ker.overObj ⟶ B.overObj)
      = X.toMessingVectorExtension.pullbackIncl f ≫ CommGroupSchemeOver.fibProdFst f X.proj
    rw [X.toMessingVectorExtension.pullbackIncl_comp_fst f]
  · rw [Category.assoc, Category.assoc]
    show _ ≫ Y.toMessingVectorExtension.pullbackIncl f
        ≫ CommGroupSchemeOver.fibProdSnd f Y.proj
      = _ ≫ pullbackMap X Y f e he ≫ CommGroupSchemeOver.fibProdSnd f Y.proj
    rw [Y.toMessingVectorExtension.pullbackIncl_comp_snd f, pullbackMap_comp_snd,
      ← Category.assoc]
    show X.toMessingVectorExtension.kerMap Y.toMessingVectorExtension e he ≫ Y.incl
      = (X.toMessingVectorExtension.pullbackIncl f
          ≫ CommGroupSchemeOver.fibProdSnd f X.proj) ≫ e
    rw [X.toMessingVectorExtension.pullbackIncl_comp_snd f]
    exact MessingVectorExtension.kerMap_comp_incl _ _ e he

/-- **A morphism of extensions over the identity of `K` pulls back.** -/
theorem isMorphismOverLF_pullbackAlong {X Y : VectorExtensionByGroup A K}
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] {e : X.E.overObj ⟶ Y.E.overObj}
    (h : IsMorphismOverLF K.idHom X Y e) :
    IsMorphismOverLF K.idHom (X.pullbackAlong f) (Y.pullbackAlong f)
      (pullbackMap X Y f e h.over_A) := by
  haveI := h.isMonHom
  refine ⟨inferInstance, pullbackMap_over_base X Y f e h.over_A, ?_⟩
  rw [kerMap_pullbackMap X Y f e h.over_A]
  exact h.ker_compat

/-- **Isomorphic extensions have isomorphic pullbacks.** -/
theorem isoByLF_pullbackAlong {X Y : VectorExtensionByGroup A K}
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] (h : IsoByLF X Y) :
    IsoByLF (X.pullbackAlong f) (Y.pullbackAlong f) := by
  obtain ⟨e, he, hei⟩ := h
  haveI := hei
  haveI := he.isMonHom
  refine ⟨pullbackMap X Y f e he.over_A, isMorphismOverLF_pullbackAlong f he, ?_⟩
  have hinv : inv e ≫ X.proj = Y.proj := by rw [IsIso.inv_comp_eq, he.over_A]
  refine ⟨pullbackMap Y X f (inv e) hinv, ?_, ?_⟩
  · refine CommGroupSchemeOver.fibProd_hom_ext' f X.proj ?_ ?_
    · rw [Category.assoc, pullbackMap_comp_fst, pullbackMap_comp_fst, Category.id_comp]
    · rw [Category.assoc, pullbackMap_comp_snd, ← Category.assoc, pullbackMap_comp_snd,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · refine CommGroupSchemeOver.fibProd_hom_ext' f Y.proj ?_ ?_
    · rw [Category.assoc, pullbackMap_comp_fst, pullbackMap_comp_fst, Category.id_comp]
    · rw [Category.assoc, pullbackMap_comp_snd, ← Category.assoc, pullbackMap_comp_snd,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **The pullback map on isomorphism classes**, `f^* : Ext(A, K) → Ext(B, K)`
(Mazur–Messing, LNM 370, Ch. I: `Ext(−, K)` is contravariant in the base group
scheme). -/
def extPullbackLF (f : B.overObj ⟶ A.overObj) [IsMonHom f] :
    ExtVecClassLF A K → ExtVecClassLF B K :=
  Quotient.map (fun X => X.pullbackAlong f) (fun _ _ h => isoByLF_pullbackAlong f h)

@[simp] lemma extPullbackLF_extClassLF (X : VectorExtensionByGroup A K)
    (f : B.overObj ⟶ A.overObj) [IsMonHom f] :
    extPullbackLF f (extClassLF X) = extClassLF (X.pullbackAlong f) := rfl

/-! ## 6. The class of an extension dies after pulling back along its projection -/

variable (X : VectorExtensionByGroup A K)

instance isMonHom_diagonalSection : IsMonHom X.diagonalSection :=
  CommGroupSchemeOver.fibProdLift_isMonHom (G := X.E) X.proj X.proj
    (𝟙 X.E.overObj) (𝟙 X.E.overObj) rfl

/-- **The diagonal is a homomorphic splitting**: the section `e ↦ (e, e)` of the
pullback of `X` along its own projection is a homomorphism of group schemes. -/
def diagonalHomSplitting : (X.pullbackAlong X.proj).HomSplitting where
  toSplitting := X.diagonalSplitting
  sec_isMonHom := X.isMonHom_diagonalSection

/-- **The class of an extension becomes zero after pulling it back along its own
projection** (Messing, LNM 264, Ch. I: the fppf `K`-torsor `E → A` is trivialised
by the base change `E → A`, and here even as an extension of group schemes,
because the diagonal is a homomorphism).

This is the sharp form of `pullbackAlongProj_isSplit`: not merely a scheme-
theoretic section, but triviality of the class in `Ext(E, K)`. -/
theorem extClassLF_pullbackAlongProj :
    extClassLF (X.pullbackAlong X.proj) = extClassLF (trivialExtension X.E K) :=
  extClassLF_eq_trivial_iff_nonempty_homSplitting.2 ⟨X.diagonalHomSplitting⟩

/-- **The pullback map kills the class of `X` along its own projection**: the
image of `[X] ∈ Ext(A, K)` under `proj^* : Ext(A, K) → Ext(E, K)` is the zero
class. -/
theorem extPullbackLF_proj_extClassLF :
    extPullbackLF X.proj (extClassLF X) = extClassLF (trivialExtension X.E K) :=
  X.extClassLF_pullbackAlongProj


/-! ## 7. Composition of pullbacks, and the descent datum along `E → A` -/

section Comp

variable {C : CommGroupSchemeOver S} (X : VectorExtensionByGroup A K)
  (f : B.overObj ⟶ A.overObj) [IsMonHom f] (g : C.overObj ⟶ B.overObj) [IsMonHom g]

/-- The middle component `C ×_A E ⟶ B ×_A E` of the comparison morphism of the
two ways of pulling `X` back to `C`: it sends `(c, e)` to `(g c, e)`. -/
def pullbackCompMid :
    (X.pullbackAlong (g ≫ f)).E.overObj ⟶ (X.pullbackAlong f).E.overObj :=
  CommGroupSchemeOver.fibProdLift f X.proj
    (CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj ≫ g)
    (CommGroupSchemeOver.fibProdSnd (g ≫ f) X.proj)
    (by
      rw [Category.assoc]
      exact CommGroupSchemeOver.fibProdFst_comp_base (g ≫ f) X.proj)

@[simp] lemma pullbackCompMid_comp_fst :
    X.pullbackCompMid f g ≫ CommGroupSchemeOver.fibProdFst f X.proj
      = CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj ≫ g :=
  CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

@[simp] lemma pullbackCompMid_comp_snd :
    X.pullbackCompMid f g ≫ CommGroupSchemeOver.fibProdSnd f X.proj
      = CommGroupSchemeOver.fibProdSnd (g ≫ f) X.proj :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

instance isMonHom_pullbackCompMid : IsMonHom (X.pullbackCompMid f g) :=
  CommGroupSchemeOver.fibProdLift_isMonHom
    (G := CommGroupSchemeOver.fibProd (g ≫ f) X.proj) f X.proj _ _ _

/-- **The comparison morphism `C ×_A E ⟶ C ×_B (B ×_A E)`** of the two ways of
pulling `X` back to `C` (Mazur–Messing, LNM 370, Ch. I: the pullback of
extensions is a functor, `(g ≫ f)^* = g^* ∘ f^*`). -/
def pullbackCompHom :
    (X.pullbackAlong (g ≫ f)).E.overObj
      ⟶ ((X.pullbackAlong f).pullbackAlong g).E.overObj :=
  CommGroupSchemeOver.fibProdLift g (X.pullbackAlong f).proj
    (CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj) (X.pullbackCompMid f g)
    (by rw [pullbackAlong_proj, X.pullbackCompMid_comp_fst f g])

@[simp] lemma pullbackCompHom_comp_fst :
    X.pullbackCompHom f g ≫ CommGroupSchemeOver.fibProdFst g (X.pullbackAlong f).proj
      = CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj :=
  CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

@[simp] lemma pullbackCompHom_comp_snd :
    X.pullbackCompHom f g ≫ CommGroupSchemeOver.fibProdSnd g (X.pullbackAlong f).proj
      = X.pullbackCompMid f g :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

instance isMonHom_pullbackCompHom : IsMonHom (X.pullbackCompHom f g) :=
  CommGroupSchemeOver.fibProdLift_isMonHom
    (G := CommGroupSchemeOver.fibProd (g ≫ f) X.proj) g (X.pullbackAlong f).proj _ _ _

/-- **The comparison morphism `C ×_B (B ×_A E) ⟶ C ×_A E`** in the other
direction: it sends `(c, (b, e))` to `(c, e)`. -/
def pullbackCompInv :
    ((X.pullbackAlong f).pullbackAlong g).E.overObj
      ⟶ (X.pullbackAlong (g ≫ f)).E.overObj :=
  CommGroupSchemeOver.fibProdLift (g ≫ f) X.proj
    (CommGroupSchemeOver.fibProdFst g (X.pullbackAlong f).proj)
    (CommGroupSchemeOver.fibProdSnd g (X.pullbackAlong f).proj
      ≫ CommGroupSchemeOver.fibProdSnd f X.proj)
    (by
      have h₁ : CommGroupSchemeOver.fibProdFst g (X.pullbackAlong f).proj ≫ g
          = CommGroupSchemeOver.fibProdSnd g (X.pullbackAlong f).proj
              ≫ (X.pullbackAlong f).proj :=
        CommGroupSchemeOver.fibProdFst_comp_base g (X.pullbackAlong f).proj
      have h₂ : (X.pullbackAlong f).proj ≫ f
          = CommGroupSchemeOver.fibProdSnd f X.proj ≫ X.proj :=
        CommGroupSchemeOver.fibProdFst_comp_base f X.proj
      rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc])

@[simp] lemma pullbackCompInv_comp_fst :
    X.pullbackCompInv f g ≫ CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj
      = CommGroupSchemeOver.fibProdFst g (X.pullbackAlong f).proj :=
  CommGroupSchemeOver.fibProdLift_comp_fst _ _ _ _ _

@[simp] lemma pullbackCompInv_comp_snd :
    X.pullbackCompInv f g ≫ CommGroupSchemeOver.fibProdSnd (g ≫ f) X.proj
      = CommGroupSchemeOver.fibProdSnd g (X.pullbackAlong f).proj
          ≫ CommGroupSchemeOver.fibProdSnd f X.proj :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

instance isMonHom_pullbackCompInv : IsMonHom (X.pullbackCompInv f g) :=
  CommGroupSchemeOver.fibProdLift_isMonHom
    (G := CommGroupSchemeOver.fibProd g (X.pullbackAlong f).proj) (g ≫ f) X.proj _ _ _

lemma pullbackCompHom_comp_inv :
    X.pullbackCompHom f g ≫ X.pullbackCompInv f g = 𝟙 _ := by
  refine CommGroupSchemeOver.fibProd_hom_ext' (g ≫ f) X.proj ?_ ?_
  · rw [Category.assoc, pullbackCompInv_comp_fst, pullbackCompHom_comp_fst, Category.id_comp]
  · rw [Category.assoc, pullbackCompInv_comp_snd, ← Category.assoc, pullbackCompHom_comp_snd,
      pullbackCompMid_comp_snd, Category.id_comp]

lemma pullbackCompInv_comp_hom :
    X.pullbackCompInv f g ≫ X.pullbackCompHom f g = 𝟙 _ := by
  refine CommGroupSchemeOver.fibProd_hom_ext' g (X.pullbackAlong f).proj ?_ ?_
  · rw [Category.assoc, pullbackCompHom_comp_fst, pullbackCompInv_comp_fst, Category.id_comp]
  · rw [Category.assoc, pullbackCompHom_comp_snd, Category.id_comp]
    refine CommGroupSchemeOver.fibProd_hom_ext' f X.proj ?_ ?_
    · rw [Category.assoc, pullbackCompMid_comp_fst, ← Category.assoc, pullbackCompInv_comp_fst]
      exact CommGroupSchemeOver.fibProdFst_comp_base g (X.pullbackAlong f).proj
    · rw [Category.assoc, pullbackCompMid_comp_snd, pullbackCompInv_comp_snd]

/-- The two comparison morphisms are mutually inverse, so the comparison
morphism is an isomorphism of `S`-schemes. -/
instance isIso_pullbackCompHom : IsIso (X.pullbackCompHom f g) :=
  ⟨X.pullbackCompInv f g, X.pullbackCompHom_comp_inv f g, X.pullbackCompInv_comp_hom f g⟩

/-- **The comparison morphism respects the kernel inclusions**: both pullbacks
have the same kernel `K`, included by `k ↦ (0, k)`, and the comparison morphism
matches the two inclusions. -/
lemma pullbackIncl_comp_pullbackCompHom :
    (X.pullbackAlong (g ≫ f)).incl ≫ X.pullbackCompHom f g
      = ((X.pullbackAlong f).pullbackAlong g).incl := by
  have e₁ : (X.pullbackAlong (g ≫ f)).incl
      ≫ CommGroupSchemeOver.fibProdFst (g ≫ f) X.proj = 1 :=
    X.toMessingVectorExtension.pullbackIncl_comp_fst (g ≫ f)
  have e₂ : ((X.pullbackAlong f).pullbackAlong g).incl
      ≫ CommGroupSchemeOver.fibProdFst g (X.pullbackAlong f).proj = 1 :=
    (X.pullbackAlong f).toMessingVectorExtension.pullbackIncl_comp_fst g
  have e₃ : ((X.pullbackAlong f).pullbackAlong g).incl
      ≫ CommGroupSchemeOver.fibProdSnd g (X.pullbackAlong f).proj
      = (X.pullbackAlong f).incl :=
    (X.pullbackAlong f).toMessingVectorExtension.pullbackIncl_comp_snd g
  have e₄ : (X.pullbackAlong f).incl ≫ CommGroupSchemeOver.fibProdFst f X.proj = 1 :=
    X.toMessingVectorExtension.pullbackIncl_comp_fst f
  have e₅ : (X.pullbackAlong (g ≫ f)).incl
      ≫ CommGroupSchemeOver.fibProdSnd (g ≫ f) X.proj = X.incl :=
    X.toMessingVectorExtension.pullbackIncl_comp_snd (g ≫ f)
  have e₆ : (X.pullbackAlong f).incl ≫ CommGroupSchemeOver.fibProdSnd f X.proj = X.incl :=
    X.toMessingVectorExtension.pullbackIncl_comp_snd f
  refine CommGroupSchemeOver.fibProd_hom_ext' g (X.pullbackAlong f).proj ?_ ?_
  · rw [Category.assoc, pullbackCompHom_comp_fst, e₁, e₂]
  · rw [Category.assoc, pullbackCompHom_comp_snd, e₃]
    refine CommGroupSchemeOver.fibProd_hom_ext' f X.proj ?_ ?_
    · rw [Category.assoc, pullbackCompMid_comp_fst, ← Category.assoc, e₁, MonObj.one_comp, e₄]
    · rw [Category.assoc, pullbackCompMid_comp_snd, e₅, e₆]

/-- **The comparison morphism induces the identity on kernels.** -/
lemma kerMap_pullbackCompHom :
    (X.pullbackAlong (g ≫ f)).toMessingVectorExtension.kerMap
        ((X.pullbackAlong f).pullbackAlong g).toMessingVectorExtension
        (X.pullbackCompHom f g) (X.pullbackCompHom_comp_fst f g)
      = 𝟙 X.ker.overObj := by
  refine MessingVectorExtension.kerMap_eq _ _ _ ?_
  exact (Category.id_comp _).trans (X.pullbackIncl_comp_pullbackCompHom f g).symm

/-- **Pullback of extensions is functorial**: pulling `X` back along `f` and then
along `g` gives the same extension of `C` as pulling it back along `g ≫ f`, and
the comparison morphism is an isomorphism of extensions with kernel `K`
(Mazur–Messing, LNM 370, Ch. I). -/
theorem isoByLF_pullbackAlong_comp :
    IsoByLF (X.pullbackAlong (g ≫ f)) ((X.pullbackAlong f).pullbackAlong g) := by
  refine ⟨X.pullbackCompHom f g, ⟨inferInstance, X.pullbackCompHom_comp_fst f g, ?_⟩,
    inferInstance⟩
  rw [X.kerMap_pullbackCompHom f g]
  simp only [LocallyFreeVectorGroup.idHom, GroupSchemeHomOver.overHom_id, Category.comp_id]
  exact Category.id_comp _

end Comp

/-- **Pulling back along equal homomorphisms gives isomorphic extensions.** -/
theorem isoByLF_pullbackAlong_congr (X : VectorExtensionByGroup A K)
    {f₁ f₂ : B.overObj ⟶ A.overObj} [IsMonHom f₁] [IsMonHom f₂] (h : f₁ = f₂) :
    IsoByLF (X.pullbackAlong f₁) (X.pullbackAlong f₂) := by
  subst h
  exact IsoByLF.refl _

/-! ### The descent datum of the trivialised extension along the cover `E → A` -/

variable (X : VectorExtensionByGroup A K)

/-- **The descent datum of the trivialised extension along the fppf cover
`E → A`** (Messing, LNM 264, Ch. I).

Write `X' = proj^*X` for the pullback of `X` along its own projection, which is
trivial by `extClassLF_pullbackAlongProj`, and let
`q₁ = (X.pullbackAlong X.proj).proj` and `q₂ = X.pullbackHom X.proj` be the two
projections `E ×_A E ⟶ E` of the cover.  Then the two pullbacks of `X'` to
`E ×_A E` are isomorphic as extensions with kernel `K`, because both are the
pullback of `X` along `q₁ ≫ proj = q₂ ≫ proj`.

This is the descent datum of the general contracted-product construction
(`CONTRACTED_PRODUCT_SPLIT_REPORT.md` §4, item 3); what is still missing for the
general case is *effectivity* of this datum (item 4), i.e. fppf descent for
affine morphisms, which the pinned Mathlib does not provide. -/
theorem isoByLF_descentDatum :
    IsoByLF ((X.pullbackAlong X.proj).pullbackAlong (X.pullbackAlong X.proj).proj)
      ((X.pullbackAlong X.proj).pullbackAlong
        (X.toMessingVectorExtension.pullbackHom X.proj)) := by
  have h₁ := X.isoByLF_pullbackAlong_comp X.proj (X.pullbackAlong X.proj).proj
  have h₂ := X.isoByLF_pullbackAlong_comp X.proj
    (X.toMessingVectorExtension.pullbackHom X.proj)
  have hc : IsoByLF (X.pullbackAlong ((X.pullbackAlong X.proj).proj ≫ X.proj))
      (X.pullbackAlong (X.toMessingVectorExtension.pullbackHom X.proj ≫ X.proj)) :=
    X.isoByLF_pullbackAlong_congr
      (CommGroupSchemeOver.fibProdFst_comp_base X.proj X.proj)
  exact h₁.symm.trans (hc.trans h₂)



/-! ## 8. `Ext(−, K)` is an actual contravariant functor -/

section Id

variable (X : VectorExtensionByGroup A K)

/-- The comparison morphism `A ×_A E ⟶ E` of the pullback of `X` along the
identity of `A`: the second projection. -/
def pullbackIdHom : (X.pullbackAlong (𝟙 A.overObj)).E.overObj ⟶ X.E.overObj :=
  CommGroupSchemeOver.fibProdSnd (𝟙 A.overObj) X.proj

/-- The comparison morphism `E ⟶ A ×_A E` in the other direction,
`e ↦ (proj e, e)`. -/
def pullbackIdInv : X.E.overObj ⟶ (X.pullbackAlong (𝟙 A.overObj)).E.overObj :=
  CommGroupSchemeOver.fibProdLift (𝟙 A.overObj) X.proj X.proj (𝟙 X.E.overObj)
    (by rw [Category.comp_id, Category.id_comp])

lemma pullbackIdInv_comp_hom : X.pullbackIdInv ≫ X.pullbackIdHom = 𝟙 X.E.overObj :=
  CommGroupSchemeOver.fibProdLift_comp_snd _ _ _ _ _

lemma pullbackIdHom_comp_inv : X.pullbackIdHom ≫ X.pullbackIdInv = 𝟙 _ := by
  refine CommGroupSchemeOver.fibProd_hom_ext' (𝟙 A.overObj) X.proj ?_ ?_
  · rw [Category.assoc, pullbackIdInv, CommGroupSchemeOver.fibProdLift_comp_fst,
      Category.id_comp]
    exact (CommGroupSchemeOver.fibProdFst_comp_base (𝟙 A.overObj) X.proj).symm.trans
      (Category.comp_id _)
  · rw [Category.assoc, pullbackIdInv, CommGroupSchemeOver.fibProdLift_comp_snd,
      Category.comp_id, Category.id_comp]
    rfl

instance isIso_pullbackIdHom : IsIso X.pullbackIdHom :=
  ⟨X.pullbackIdInv, X.pullbackIdHom_comp_inv, X.pullbackIdInv_comp_hom⟩

instance isMonHom_pullbackIdHom : IsMonHom X.pullbackIdHom :=
  CommGroupSchemeOver.isMonHom_fibProdSnd (𝟙 A.overObj) X.proj

lemma pullbackIdHom_comp_proj : X.pullbackIdHom ≫ X.proj = (X.pullbackAlong (𝟙 A.overObj)).proj :=
  (CommGroupSchemeOver.fibProdFst_comp_base (𝟙 A.overObj) X.proj).symm.trans (Category.comp_id _)

/-- The comparison morphism of the pullback along the identity induces the
identity on kernels. -/
lemma kerMap_pullbackIdHom :
    (X.pullbackAlong (𝟙 A.overObj)).toMessingVectorExtension.kerMap
        X.toMessingVectorExtension X.pullbackIdHom X.pullbackIdHom_comp_proj
      = 𝟙 X.ker.overObj := by
  refine MessingVectorExtension.kerMap_eq _ _ _ ?_
  exact (Category.id_comp _).trans
    (X.toMessingVectorExtension.pullbackIncl_comp_snd (𝟙 A.overObj)).symm

/-- **Pulling back along the identity changes nothing**, up to an isomorphism of
extensions with kernel `K` (Mazur–Messing, LNM 370, Ch. I). -/
theorem isoByLF_pullbackAlong_id : IsoByLF (X.pullbackAlong (𝟙 A.overObj)) X := by
  refine ⟨X.pullbackIdHom, ⟨inferInstance, X.pullbackIdHom_comp_proj, ?_⟩, inferInstance⟩
  rw [X.kerMap_pullbackIdHom]
  simp only [LocallyFreeVectorGroup.idHom, GroupSchemeHomOver.overHom_id, Category.comp_id]
  exact Category.id_comp _

end Id

/-- **`Ext(−, K)` is a contravariant functor in the base group scheme: the unit
law.**  The pullback map along the identity of `A` is the identity of
`Ext(A, K)` (Mazur–Messing, LNM 370, Ch. I). -/
theorem extPullbackLF_id :
    extPullbackLF (K := K) (𝟙 A.overObj) = (id : ExtVecClassLF A K → ExtVecClassLF A K) := by
  funext c
  induction c using Quotient.inductionOn with
  | h X => exact extClassLF_eq_iff.2 X.isoByLF_pullbackAlong_id

/-- **`Ext(−, K)` is a contravariant functor in the base group scheme: the
composition law.**  Pulling back along `g ≫ f` is pulling back along `f` and
then along `g` (Mazur–Messing, LNM 370, Ch. I). -/
theorem extPullbackLF_comp {C : CommGroupSchemeOver S} (f : B.overObj ⟶ A.overObj) [IsMonHom f]
    (g : C.overObj ⟶ B.overObj) [IsMonHom g] :
    extPullbackLF (K := K) (g ≫ f) = extPullbackLF g ∘ extPullbackLF f := by
  funext c
  induction c using Quotient.inductionOn with
  | h X => exact extClassLF_eq_iff.2 (X.isoByLF_pullbackAlong_comp f g)


end VectorExtensionByGroup

/-- **The pushout of the pulled-back extension along `φ` exists** as an actual
extension of `E` by `V`, with an actual morphism of extensions from the
pulled-back extension realising it as the pushout (Mazur–Messing, LNM 370,
Ch. I).  No hypothesis at all is used: the pulled-back extension is split by the
diagonal, and round 6H constructs the contracted product of a split extension. -/
theorem vectorExtensionPushoutLF_pullbackAlongProj {K V : LocallyFreeVectorGroup S}
    (X : VectorExtensionByGroup A K) (φ : LocallyFreeVectorGroupHom K V) :
    ∃ (Y : VectorExtensionByGroup X.E V) (u : (X.pullbackAlong X.proj).E.overObj ⟶ Y.E.overObj),
      IsExtensionPushoutLF φ (X.pullbackAlong X.proj) Y u := by
  obtain ⟨D, I⟩ := X.contractedProductQuotient_pullbackAlongProj φ
  exact ⟨D.extension I, D.u, D.isExtensionPushoutLF_u I⟩

end Messing
end Dieudonne
end Va3
