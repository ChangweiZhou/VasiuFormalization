import RequestProject.Crystalline.LieGroupScheme

/-!
# Universal vector extensions: functoriality and base change

Informal source references.

* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. IV: the universal vector extension `0 → V → E(G) → G → 0` is functorial
  in `G` and compatible with base change.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2.

`RequestProject/Crystalline/DieudonneCrystalBoundaries.lean` defines
`Va3.Dieudonne.VectorExtension` and `IsUniversalVectorExtension` and proves
**uniqueness**.  This file adds the two remaining structural properties of §3 of
the round, for actual extensions and with the **intrinsic** class
`VasiuICM.IsVectorGroup` of vectorial group schemes:

* **functoriality**: an isomorphism `A ≅ B` of commutative group schemes
  transports vector extensions and universal vector extensions
  (`VectorExtension.transport`, `IsUniversalVectorExtension.transport`), and a
  homomorphism `A ⟶ B` induces a homomorphism `E(A) ⟶ E(B)` over it as soon as
  the pullback extension is available (`exists_hom_over_of_pullbackDatum`);
* **base change**: the base change of an actual vector extension along
  `g : T ⟶ S` is an actual vector extension of the base-changed group
  (`VectorExtension.baseChange`), including the exactness in the middle, which
  is proved here from the universal property of the fibre product.  The only
  input that is *not* automatic is that the base-changed projection is again an
  epimorphism, which is therefore an explicit hypothesis.

Existence of the universal vector extension remains the single theorem boundary
`Va3.Dieudonne.UniversalVectorExtensionExistsStatement`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne

variable {S T : Scheme.{u}}

/-- The trivial homomorphism of `Over S` between group schemes, on carriers. -/
lemma one_left {Z : Over S} {G : CommGroupSchemeOver S} :
    (1 : Z ⟶ G.overObj).left = Z.hom ≫ G.one := rfl

/-! ### The morphism of `Over S` underlying an isomorphism of group schemes -/

section IsoOver

variable {G H : CommGroupSchemeOver S}

/-- The two composites of an isomorphism of group schemes with its inverse are
the identity, on the level of `Over S`. -/
lemma _root_.VasiuICM.GroupSchemeIsoOver.overHom_comp_symm (e : GroupSchemeIsoOver G H) :
    e.overHom ≫ e.symm.overHom = 𝟙 _ := by
  apply Over.OverMorphism.ext
  show e.toHom ≫ inv e.toHom = 𝟙 _
  simp

/-- The two composites of an isomorphism of group schemes with its inverse are
the identity, on the level of `Over S`. -/
lemma _root_.VasiuICM.GroupSchemeIsoOver.symm_overHom_comp (e : GroupSchemeIsoOver G H) :
    e.symm.overHom ≫ e.overHom = 𝟙 _ := by
  apply Over.OverMorphism.ext
  show inv e.toHom ≫ e.toHom = 𝟙 _
  simp

/-- An isomorphism of group schemes is an isomorphism in `Over S`. -/
instance _root_.VasiuICM.GroupSchemeIsoOver.isIso_overHom (e : GroupSchemeIsoOver G H) : IsIso e.overHom :=
  ⟨e.symm.overHom, e.overHom_comp_symm, e.symm_overHom_comp⟩

/-- The inverse in `Over S` of an isomorphism of group schemes is the morphism
underlying the inverse isomorphism; in particular it is a homomorphism. -/
lemma _root_.VasiuICM.GroupSchemeIsoOver.inv_overHom (e : GroupSchemeIsoOver G H) :
    inv e.overHom = e.symm.overHom :=
  IsIso.inv_eq_of_hom_inv_id e.overHom_comp_symm

end IsoOver

/-! ### Functoriality along an isomorphism of the base group -/

section Transport

variable {Vec : CommGroupSchemeOver S → Prop} {A B : CommGroupSchemeOver S}

/-- **Transport of a vector extension along an isomorphism of the base group.**

If `A ≅ B` as group schemes over `S`, then an extension of `A` by a vectorial
group scheme is an extension of `B`, with the same total space. -/
def VectorExtension.transport (X : VectorExtension Vec A) (e : GroupSchemeIsoOver A B) :
    VectorExtension Vec B where
  E := X.E
  ker := X.ker
  ker_vec := X.ker_vec
  incl := X.incl
  incl_isMonHom := X.incl_isMonHom
  proj := X.proj ≫ e.overHom
  proj_isMonHom := by haveI := X.proj_isMonHom; infer_instance
  comp_trivial := by
    rw [← Category.assoc, X.comp_trivial, MonObj.one_comp]
  proj_epi := by
    haveI := X.proj_epi
    infer_instance
  incl_isKernel := by
    intro Z h hh
    refine X.incl_isKernel h ?_
    have hcomp : (h ≫ X.proj) ≫ e.overHom = (1 : Z ⟶ B.overObj) := by
      rw [Category.assoc]; exact hh
    calc h ≫ X.proj
        = ((h ≫ X.proj) ≫ e.overHom) ≫ e.symm.overHom := by
          rw [Category.assoc, e.overHom_comp_symm, Category.comp_id]
      _ = (1 : Z ⟶ B.overObj) ≫ e.symm.overHom := by rw [hcomp]
      _ = 1 := MonObj.one_comp _

/-- **Universality is transported along an isomorphism of the base group.** -/
theorem IsUniversalVectorExtension.transport {X : VectorExtension Vec A}
    (hX : IsUniversalVectorExtension X) (e : GroupSchemeIsoOver A B) :
    IsUniversalVectorExtension (X.transport e) := by
  have hcancel : e.overHom ≫ e.symm.overHom = 𝟙 _ := e.overHom_comp_symm
  have hcancel' : e.symm.overHom ≫ e.overHom = 𝟙 _ := e.symm_overHom_comp
  intro Y
  obtain ⟨f, ⟨hfmon, hf⟩, huf⟩ := hX (Y.transport e.symm)
  refine ⟨f, ⟨hfmon, ?_⟩, ?_⟩
  · have := congrArg (fun m => m ≫ e.overHom) hf
    simpa [VectorExtension.transport, Category.assoc, hcancel'] using! this
  · intro f' ⟨hf'mon, hf'⟩
    refine huf f' ⟨hf'mon, ?_⟩
    have := congrArg (fun m => m ≫ e.symm.overHom) hf'
    simpa [VectorExtension.transport, Category.assoc, hcancel] using! this

end Transport

/-! ### Functoriality along a homomorphism of the base group -/

section Functoriality

variable {Vec : CommGroupSchemeOver S → Prop} {A B : CommGroupSchemeOver S}

/-- **Functoriality of the universal vector extension along a homomorphism.**

Let `X` be a universal vector extension of `A` and `Y` any vector extension of
`B`.  Given a homomorphism `u : A ⟶ B` together with a *pullback datum* — a
vector extension `Z` of `A` and a homomorphism of total spaces `Z.E ⟶ Y.E`
covering `u` (classically `Z = A ×_B Y`) — the universal property produces a
homomorphism `E(A) ⟶ Y.E` over `u`.

This is the exact content of functoriality that the universal property alone
supplies; the pullback datum is what Messing's construction of the fibre-product
extension provides. -/
theorem exists_hom_over_of_pullbackDatum {X : VectorExtension Vec A}
    (hX : IsUniversalVectorExtension X) (u : GroupSchemeHomOver A B)
    (Y : VectorExtension Vec B) (Z : VectorExtension Vec A)
    (w : Z.E.overObj ⟶ Y.E.overObj) [IsMonHom w]
    (hw : w ≫ Y.proj = Z.proj ≫ u.overHom) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, IsMonHom f ∧ f ≫ Y.proj = X.proj ≫ u.overHom := by
  obtain ⟨v, ⟨hvmon, hv⟩, -⟩ := hX Z
  haveI := hvmon
  exact ⟨v ≫ w, inferInstance, by rw [Category.assoc, hw, ← Category.assoc, hv]⟩

end Functoriality

/-! ### Base change -/

section BaseChange

variable {VecS : CommGroupSchemeOver S → Prop}
  {VecT : CommGroupSchemeOver T → Prop} {A : CommGroupSchemeOver S}
  (X : VectorExtension VecS A) (g : T ⟶ S)

/-- The base change of the inclusion of the kernel. -/
abbrev inclBaseChange : (X.ker.baseChange g).overObj ⟶ (X.E.baseChange g).overObj :=
  ((GroupSchemeHomOver.ofOverHom X.incl).baseChangeHom g).overHom

/-- The base change of the projection. -/
abbrev projBaseChange : (X.E.baseChange g).overObj ⟶ (A.baseChange g).overObj :=
  ((GroupSchemeHomOver.ofOverHom X.proj).baseChangeHom g).overHom

/-- The base-changed projection is the actual pullback of the original
projection.  This is the geometric square used to transport fppf exactness to
the scalar-extended extension. -/
theorem projBaseChange_isPullback : IsPullback
    (projBaseChange X g).left
    (pullback.fst X.E.hom g)
    (pullback.fst A.hom g)
    X.proj.left := by
  have houter : IsPullback
      ((projBaseChange X g).left ≫ pullback.snd A.hom g)
      (pullback.fst X.E.hom g) g (X.proj.left ≫ A.hom) := by
    have houter0 := (IsPullback.of_hasPullback X.E.hom g).flip
    have hw : X.proj.left ≫ A.hom = X.E.hom := Over.w X.proj
    rw [hw]
    simpa [projBaseChange, GroupSchemeHomOver.overHom, homMkOver,
      GroupSchemeHomOver.baseChangeHom] using houter0
  have hright : IsPullback (pullback.snd A.hom g)
      (pullback.fst A.hom g) g A.hom :=
    (IsPullback.of_hasPullback A.hom g).flip
  apply IsPullback.of_right houter
  · simp [projBaseChange, GroupSchemeHomOver.overHom, homMkOver,
      GroupSchemeHomOver.baseChangeHom]
  · exact hright

/-- **Base change of an actual vector extension.**

The base change along `g : T ⟶ S` of an extension of `A` by a vectorial group
scheme is an extension of `A ×_S T` by a vectorial group scheme: the kernel
stays vectorial (`VasiuICM.IsVectorGroup.baseChange`), the inclusion and the
projection stay homomorphisms, the composite stays trivial, and — this is the
substantive point — the inclusion still realises the kernel of the projection,
which is proved here from the universal property of the fibre product.

The one condition that is *not* automatic for an arbitrary categorical
extension is that the base-changed projection is again an epimorphism; it is
the explicit hypothesis `hepi`.  For a Messing extension its fppf projection
supplies this condition after base change in `MessingVectorExtension.baseChange`.
-/
def VectorExtension.baseChangeOf
    (hker : VecT (X.ker.baseChange g))
    (hepi : Epi (projBaseChange X g)) :
    VectorExtension VecT (A.baseChange g) where
  E := X.E.baseChange g
  ker := X.ker.baseChange g
  ker_vec := hker
  incl := inclBaseChange X g
  incl_isMonHom := inferInstance
  proj := projBaseChange X g
  proj_isMonHom := inferInstance
  proj_epi := hepi
  comp_trivial := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    apply pullback.hom_ext
    · have h1 : (inclBaseChange X g).left ≫ pullback.fst X.E.hom g
          = pullback.fst X.ker.hom g ≫ X.incl.left := by
        simp [inclBaseChange, GroupSchemeHomOver.overHom, homMkOver,
          GroupSchemeHomOver.baseChangeHom]
      have h2 : (projBaseChange X g).left ≫ pullback.fst A.hom g
          = pullback.fst X.E.hom g ≫ X.proj.left := by
        simp [projBaseChange, GroupSchemeHomOver.overHom, homMkOver,
          GroupSchemeHomOver.baseChangeHom]
      have h3 : X.incl.left ≫ X.proj.left = X.ker.hom ≫ A.one :=
        congrArg CommaMorphism.left X.comp_trivial
      rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, h3, one_left,
        Category.assoc, CommGroupSchemeOver.baseChange_one_comp_fst]
      show pullback.fst X.ker.hom g ≫ X.ker.hom ≫ A.one
        = pullback.snd X.ker.hom g ≫ g ≫ A.one
      rw [← Category.assoc, ← Category.assoc, pullback.condition]
    · have h1 : (inclBaseChange X g).left ≫ pullback.snd X.E.hom g
          = pullback.snd X.ker.hom g := by
        simp [inclBaseChange, GroupSchemeHomOver.overHom, homMkOver,
          GroupSchemeHomOver.baseChangeHom]
      have h2 : (projBaseChange X g).left ≫ pullback.snd A.hom g
          = pullback.snd X.E.hom g := by
        simp [projBaseChange, GroupSchemeHomOver.overHom, homMkOver,
          GroupSchemeHomOver.baseChangeHom]
      rw [Category.assoc, h2, h1, one_left, Category.assoc]
      show pullback.snd X.ker.hom g = pullback.snd X.ker.hom g ≫ (A.baseChange g).one
        ≫ (A.baseChange g).hom
      rw [(A.baseChange g).one_hom, Category.comp_id]
  incl_isKernel := by
    intro Z h hh
    have hfst_incl : (inclBaseChange X g).left ≫ pullback.fst X.E.hom g
        = pullback.fst X.ker.hom g ≫ X.incl.left := by
      simp [inclBaseChange, GroupSchemeHomOver.overHom, homMkOver,
        GroupSchemeHomOver.baseChangeHom]
    have hsnd_incl : (inclBaseChange X g).left ≫ pullback.snd X.E.hom g
        = pullback.snd X.ker.hom g := by
      simp [inclBaseChange, GroupSchemeHomOver.overHom, homMkOver,
        GroupSchemeHomOver.baseChangeHom]
    have hfst_proj : (projBaseChange X g).left ≫ pullback.fst A.hom g
        = pullback.fst X.E.hom g ≫ X.proj.left := by
      simp [projBaseChange, GroupSchemeHomOver.overHom, homMkOver,
        GroupSchemeHomOver.baseChangeHom]
    have hz : h.left ≫ pullback.snd X.E.hom g = Z.hom := Over.w h
    have haE : (h.left ≫ pullback.fst X.E.hom g) ≫ X.E.hom = Z.hom ≫ g := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hz]
    -- the corresponding morphism over `S`
    have hproj : (h.left ≫ pullback.fst X.E.hom g) ≫ X.proj.left = (Z.hom ≫ g) ≫ A.one := by
      have hthis := congrArg (fun m => m.left ≫ pullback.fst A.hom g) hh
      simp only [Over.comp_left, Category.assoc, hfst_proj, one_left] at hthis
      rw [Category.assoc, hthis, CommGroupSchemeOver.baseChange_one_comp_fst, Category.assoc]
    set Z' : Over S := Over.mk (Z.hom ≫ g) with hZ'
    set h' : Z' ⟶ X.E.overObj := Over.homMk (h.left ≫ pullback.fst X.E.hom g) haE with hh'
    have h'1 : h' ≫ X.proj = 1 := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, one_left]
      exact hproj
    obtain ⟨v, hv, hvu⟩ := X.incl_isKernel h' h'1
    have hvw : v.left ≫ X.ker.hom = Z.hom ≫ g := Over.w v
    have hlift : pullback.lift v.left Z.hom hvw ≫ (X.ker.baseChange g).overObj.hom = Z.hom := by
      show pullback.lift v.left Z.hom hvw ≫ pullback.snd X.ker.hom g = Z.hom
      rw [pullback.lift_snd]
    refine ⟨Over.homMk (pullback.lift v.left Z.hom hvw) hlift, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      rw [Over.comp_left]
      apply pullback.hom_ext
      · rw [Category.assoc, hfst_incl, ← Category.assoc]
        show (pullback.lift v.left Z.hom hvw ≫ pullback.fst X.ker.hom g) ≫ X.incl.left = _
        rw [pullback.lift_fst]
        exact congrArg CommaMorphism.left hv
      · rw [Category.assoc, hsnd_incl]
        show pullback.lift v.left Z.hom hvw ≫ pullback.snd X.ker.hom g = _
        rw [pullback.lift_snd, hz]
    · intro y hy
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · have hyw : (y.left ≫ pullback.fst X.ker.hom g) ≫ X.ker.hom = Z.hom ≫ g := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
          exact congrArg (fun m => m ≫ g) (Over.w y)
        have hyv : (Over.homMk (y.left ≫ pullback.fst X.ker.hom g) hyw :
            Z' ⟶ X.ker.overObj) ≫ X.incl = h' := by
          apply Over.OverMorphism.ext
          show (y.left ≫ pullback.fst X.ker.hom g) ≫ X.incl.left
            = h.left ≫ pullback.fst X.E.hom g
          rw [Category.assoc, ← hfst_incl, ← Category.assoc]
          exact congrArg (fun m => m.left ≫ pullback.fst X.E.hom g) hy
        have := congrArg CommaMorphism.left (hvu _ hyv)
        show y.left ≫ pullback.fst X.ker.hom g
          = pullback.lift v.left Z.hom hvw ≫ pullback.fst X.ker.hom g
        rw [pullback.lift_fst]
        exact this
      · show y.left ≫ pullback.snd X.ker.hom g
          = pullback.lift v.left Z.hom hvw ≫ pullback.snd X.ker.hom g
        rw [pullback.lift_snd]
        exact Over.w y

/-- The globally free specialization of `VectorExtension.baseChangeOf`.
Global vector groups remain global vector groups after arbitrary base change. -/
def VectorExtension.baseChange
    (X : VectorExtension IsVectorGroup A) (g : T ⟶ S)
    (hepi : Epi (projBaseChange X g)) :
    VectorExtension IsVectorGroup (A.baseChange g) :=
  X.baseChangeOf g (X.ker_vec.baseChange g) hepi

end BaseChange

end Dieudonne
end Va3
