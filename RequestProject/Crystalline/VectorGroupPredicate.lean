import RequestProject.Crystalline.VectorGroupScheme
import RequestProject.Crystalline.MultiplicationByN

/-!
# Homomorphisms of group schemes, and the intrinsic class of vector groups

Informal source references.

* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I–IV: the universal vector extension of a Barsotti–Tate group is an
  extension by a **vector group**.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 (the crystal is the dual of the Lie
  algebra of the universal vector extension).

Round M-CRYS 4A had to carry the class of vector groups as an *arbitrary*
parameter `Vec : CommGroupSchemeOver S → Prop`
(`RequestProject/Crystalline/DieudonneCrystalBoundaries.lean`, §2), because no
vector group existed in the project.  With
`RequestProject/Crystalline/VectorGroupScheme.lean` supplying the actual group
schemes `V(O_S^n) = 𝔸(n; S)`, this file defines the intrinsic predicate

```text
IsVectorGroup G  ↔  G is isomorphic, as a group scheme over S,
                    to 𝔸(n; S) for some finite index type n
```

together with the notion of homomorphism used to state it, and proves the two
stability properties Messing's theory actually needs: stability under
**products** and under **base change**.  Nothing is over-generalized: the
predicate is exactly "globally isomorphic to a finite-rank vector group", and
the Zariski-local variant is defined separately (`IsVectorGroupLocally`) and
proved to be implied by the global one.

## Main declarations

* `VasiuICM.GroupSchemeHomOver` — a homomorphism of commutative group schemes
  over `S`, in fibre-product form, with its `IsMonHom` bridge.
* `VasiuICM.GroupSchemeIsoOver` — an isomorphism of group schemes over `S`.
* `VasiuICM.CommGroupSchemeOver.prod_mul_comp_fst`,
  `VasiuICM.CommGroupSchemeOver.baseChange_mul_comp_fst` — the group laws of
  the product and of the base change, computed on the actual fibre products.
* `VasiuICM.VectorGroup.baseChangeIso` — `V(O_T^n)` *is* the base change of
  `V(O_S^n)`, as group schemes.
* `VasiuICM.IsVectorGroup` — the intrinsic class of vector groups, with
  `IsVectorGroup.baseChange` and `IsVectorGroup.isVectorGroupLocally`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM

variable {S T : Scheme.{u}}

/-- Normalizing simp set: the structure morphism of the object of `Over S`
underlying a group scheme is the structure morphism of the group scheme. -/
local macro "over_dsimp" : tactic =>
  `(tactic| dsimp only [CommGroupSchemeOver.overObj, GroupSchemeOver.overObj, Over.mk_hom])

/-! ### Homomorphisms of group schemes over a base -/

/-- The morphism `f ×_S f` of fibre products induced by a morphism `f` of
carriers over `S`.  It is what expresses multiplicativity of `f`. -/
def prodMap {G H : CommGroupSchemeOver S} {f : G.carrier ⟶ H.carrier}
    (hf : f ≫ H.hom = G.hom) : sqOver G.hom ⟶ sqOver H.hom :=
  pullback.map G.hom G.hom H.hom H.hom f f (𝟙 S) (by simp [hf]) (by simp [hf])

@[reassoc (attr := simp)]
lemma prodMap_fst {G H : CommGroupSchemeOver S} {f : G.carrier ⟶ H.carrier}
    (hf : f ≫ H.hom = G.hom) :
    prodMap hf ≫ pullback.fst H.hom H.hom = pullback.fst G.hom G.hom ≫ f := by
  simp [prodMap]

@[reassoc (attr := simp)]
lemma prodMap_snd {G H : CommGroupSchemeOver S} {f : G.carrier ⟶ H.carrier}
    (hf : f ≫ H.hom = G.hom) :
    prodMap hf ≫ pullback.snd H.hom H.hom = pullback.snd G.hom G.hom ≫ f := by
  simp [prodMap]

lemma prodMap_id (G : CommGroupSchemeOver S) :
    prodMap (G := G) (H := G) (f := 𝟙 G.carrier) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

lemma prodMap_comp {G H K : CommGroupSchemeOver S} {f : G.carrier ⟶ H.carrier}
    {f' : H.carrier ⟶ K.carrier} (hf : f ≫ H.hom = G.hom) (hf' : f' ≫ K.hom = H.hom)
    (hff' : (f ≫ f') ≫ K.hom = G.hom) :
    prodMap hf ≫ prodMap hf' = prodMap hff' := by
  apply pullback.hom_ext <;> simp

/-- **A homomorphism of commutative group schemes over `S`**, presented on the
actual fibre products: a morphism of carriers over `S` preserving the identity
section and the multiplication. -/
structure GroupSchemeHomOver (G H : CommGroupSchemeOver S) where
  /-- The underlying morphism of carriers. -/
  toHom : G.carrier ⟶ H.carrier
  /-- It is a morphism over the base. -/
  hom_over : toHom ≫ H.hom = G.hom
  /-- It preserves the identity section. -/
  map_one : G.one ≫ toHom = H.one
  /-- It preserves the multiplication. -/
  map_mul : G.mul ≫ toHom = prodMap hom_over ≫ H.mul

namespace GroupSchemeHomOver

variable {G H K : CommGroupSchemeOver S}

/-- The identity homomorphism. -/
def id (G : CommGroupSchemeOver S) : GroupSchemeHomOver G G where
  toHom := 𝟙 _
  hom_over := by simp
  map_one := by simp
  map_mul := by rw [prodMap_id]; simp

/-- Composition of homomorphisms of group schemes. -/
def comp (f : GroupSchemeHomOver G H) (f' : GroupSchemeHomOver H K) :
    GroupSchemeHomOver G K where
  toHom := f.toHom ≫ f'.toHom
  hom_over := by rw [Category.assoc, f'.hom_over, f.hom_over]
  map_one := by rw [← Category.assoc, f.map_one, f'.map_one]
  map_mul := by
    rw [← Category.assoc, f.map_mul, Category.assoc, f'.map_mul, ← Category.assoc,
      prodMap_comp]

/-- **A homomorphism of group objects of `Over S` is a homomorphism of group
schemes** in the fibre-product presentation.  This is the converse of
`VasiuICM.isMonHom_homMk`, and it is what lets results stated with Mathlib's
`IsMonHom` (such as the universal property of the universal vector extension)
be fed into the constructions of this file. -/
def ofOverHom (f : G.overObj ⟶ H.overObj) [IsMonHom f] : GroupSchemeHomOver G H where
  toHom := f.left
  hom_over := Over.w f
  map_one := congrArg CommaMorphism.left (IsMonHom.one_hom f)
  map_mul := by
    have h := congrArg CommaMorphism.left (IsMonHom.mul_hom f)
    rw [Over.comp_left, Over.comp_left, Over.tensorHom_left] at h
    exact h

@[simp] lemma ofOverHom_toHom (f : G.overObj ⟶ H.overObj) [IsMonHom f] :
    (ofOverHom f).toHom = f.left := rfl

/-- A homomorphism of group schemes, as a morphism of the underlying objects of
`Over S`. -/
def overHom (f : GroupSchemeHomOver G H) : G.overObj ⟶ H.overObj :=
  homMkOver G H f.hom_over

instance (f : GroupSchemeHomOver G H) : IsMonHom f.overHom :=
  isMonHom_homMk G H f.hom_over f.map_one f.map_mul

@[simp] lemma overHom_left (f : GroupSchemeHomOver G H) : f.overHom.left = f.toHom := rfl

end GroupSchemeHomOver

/-- **An isomorphism of commutative group schemes over `S`**: a homomorphism
whose underlying morphism of carriers is an isomorphism of schemes. -/
structure GroupSchemeIsoOver (G H : CommGroupSchemeOver S) extends
    GroupSchemeHomOver G H where
  /-- The underlying morphism of carriers is an isomorphism of schemes. -/
  isIso_toHom : IsIso toHom

attribute [instance] GroupSchemeIsoOver.isIso_toHom

namespace GroupSchemeIsoOver

variable {G H K : CommGroupSchemeOver S}

/-- Every group scheme is isomorphic to itself. -/
def refl (G : CommGroupSchemeOver S) : GroupSchemeIsoOver G G where
  toGroupSchemeHomOver := GroupSchemeHomOver.id G
  isIso_toHom := by dsimp [GroupSchemeHomOver.id]; infer_instance

/-- Composition of isomorphisms of group schemes. -/
def trans (e : GroupSchemeIsoOver G H) (e' : GroupSchemeIsoOver H K) :
    GroupSchemeIsoOver G K where
  toGroupSchemeHomOver := e.toGroupSchemeHomOver.comp e'.toGroupSchemeHomOver
  isIso_toHom := by dsimp [GroupSchemeHomOver.comp]; infer_instance

/-- **The inverse of an isomorphism of group schemes is a homomorphism**, so
isomorphism of group schemes is a symmetric relation. -/
def symm (e : GroupSchemeIsoOver G H) : GroupSchemeIsoOver H G where
  toHom := inv e.toHom
  hom_over := by rw [IsIso.inv_comp_eq, e.hom_over]
  map_one := by rw [IsIso.comp_inv_eq, e.map_one]
  map_mul := by
    have hinv : inv e.toHom ≫ G.hom = H.hom := by rw [IsIso.inv_comp_eq, e.hom_over]
    have key : prodMap hinv ≫ prodMap e.hom_over = 𝟙 _ := by
      apply pullback.hom_ext <;> simp
    rw [IsIso.comp_inv_eq, Category.assoc, e.map_mul, ← Category.assoc, key, Category.id_comp]
  isIso_toHom := inferInstance

end GroupSchemeIsoOver

/-! ### The group laws of the product and of the base change

Both are computed on the actual fibre products, which is what makes the
stability proofs below concrete. -/

namespace CommGroupSchemeOver

variable (G H : CommGroupSchemeOver S) (g : T ⟶ S)

@[reassoc]
lemma prod_mul_comp_fst : (G.prod H).mul ≫ pullback.fst G.hom H.hom
    = pullback.map _ _ _ _ (pullback.fst G.hom H.hom) (pullback.fst G.hom H.hom) (𝟙 S)
        (by simp [pullback.condition]) (by simp [pullback.condition]) ≫ G.mul := by
  have h := congrArg CommaMorphism.left (IsMonHom.mul_hom (fst G.overObj H.overObj))
  rw [Over.comp_left, Over.comp_left, Over.tensorHom_left] at h
  exact h

@[reassoc]
lemma prod_mul_comp_snd : (G.prod H).mul ≫ pullback.snd G.hom H.hom
    = pullback.map _ _ _ _ (pullback.snd G.hom H.hom) (pullback.snd G.hom H.hom) (𝟙 S)
        (by simp [pullback.condition]) (by simp [pullback.condition]) ≫ H.mul := by
  have h := congrArg CommaMorphism.left (IsMonHom.mul_hom (snd G.overObj H.overObj))
  rw [Over.comp_left, Over.comp_left, Over.tensorHom_left] at h
  exact h

@[reassoc]
lemma prod_one_comp_fst : (G.prod H).one ≫ pullback.fst G.hom H.hom = G.one :=
  congrArg CommaMorphism.left (IsMonHom.one_hom (fst G.overObj H.overObj))

@[reassoc]
lemma prod_one_comp_snd : (G.prod H).one ≫ pullback.snd G.hom H.hom = H.one :=
  congrArg CommaMorphism.left (IsMonHom.one_hom (snd G.overObj H.overObj))

end CommGroupSchemeOver

/-! ### Functoriality of products and base change on homomorphisms -/

section Functoriality

variable {G H G' H' : CommGroupSchemeOver S}

/-- The product of two homomorphisms of group schemes. -/
def GroupSchemeHomOver.prodMapHom (f : GroupSchemeHomOver G G') (h : GroupSchemeHomOver H H') :
    GroupSchemeHomOver (G.prod H) (G'.prod H') where
  toHom := pullback.map G.hom H.hom G'.hom H'.hom f.toHom h.toHom (𝟙 S)
    (by simp [f.hom_over]) (by simp [h.hom_over])
  hom_over := by
    show _ ≫ pullback.fst G'.hom H'.hom ≫ G'.hom = pullback.fst G.hom H.hom ≫ G.hom
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, f.hom_over]
  map_one := by
    apply pullback.hom_ext
    · over_dsimp
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        CommGroupSchemeOver.prod_one_comp_fst, f.map_one,
        CommGroupSchemeOver.prod_one_comp_fst]
    · over_dsimp
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        CommGroupSchemeOver.prod_one_comp_snd, h.map_one,
        CommGroupSchemeOver.prod_one_comp_snd]
  map_mul := by
    apply pullback.hom_ext
    · over_dsimp
      simp only [Category.assoc, pullback.lift_fst,
        CommGroupSchemeOver.prod_mul_comp_fst_assoc, f.map_mul,
        CommGroupSchemeOver.prod_mul_comp_fst]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodMap]
    · over_dsimp
      simp only [Category.assoc, pullback.lift_snd,
        CommGroupSchemeOver.prod_mul_comp_snd_assoc, h.map_mul,
        CommGroupSchemeOver.prod_mul_comp_snd]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodMap]

/-- **The universal property of the product of group schemes**: a pair of
homomorphisms `K ⟶ G` and `K ⟶ H` over `S` determines a homomorphism
`K ⟶ G ×_S H`. -/
def GroupSchemeHomOver.lift {K : CommGroupSchemeOver S} (f : GroupSchemeHomOver K G)
    (h : GroupSchemeHomOver K H) : GroupSchemeHomOver K (G.prod H) where
  toHom := pullback.lift f.toHom h.toHom (by over_dsimp; rw [f.hom_over, h.hom_over])
  hom_over := by
    show pullback.lift _ _ _ ≫ pullback.fst G.hom H.hom ≫ G.hom = K.hom
    rw [← Category.assoc, pullback.lift_fst, f.hom_over]
  map_one := by
    apply pullback.hom_ext
    · over_dsimp
      rw [Category.assoc, pullback.lift_fst, CommGroupSchemeOver.prod_one_comp_fst, f.map_one]
    · over_dsimp
      rw [Category.assoc, pullback.lift_snd, CommGroupSchemeOver.prod_one_comp_snd, h.map_one]
  map_mul := by
    apply pullback.hom_ext
    · over_dsimp
      simp only [Category.assoc, pullback.lift_fst,
        CommGroupSchemeOver.prod_mul_comp_fst, f.map_mul]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodMap]
    · over_dsimp
      simp only [Category.assoc, pullback.lift_snd,
        CommGroupSchemeOver.prod_mul_comp_snd, h.map_mul]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodMap]

/-- The product of two isomorphisms of group schemes. -/
def GroupSchemeIsoOver.prodMapIso (e : GroupSchemeIsoOver G G') (e' : GroupSchemeIsoOver H H') :
    GroupSchemeIsoOver (G.prod H) (G'.prod H') where
  toGroupSchemeHomOver := e.toGroupSchemeHomOver.prodMapHom e'.toGroupSchemeHomOver
  isIso_toHom := by
    dsimp [GroupSchemeHomOver.prodMapHom]
    exact ⟨pullback.map G'.hom H'.hom G.hom H.hom (inv e.toHom) (inv e'.toHom) (𝟙 S)
      (by rw [Category.comp_id, IsIso.eq_inv_comp]; exact e.hom_over)
      (by rw [Category.comp_id, IsIso.eq_inv_comp]; exact e'.hom_over),
      by apply pullback.hom_ext <;> simp, by apply pullback.hom_ext <;> simp⟩

variable (g : T ⟶ S)

/-- The base change of a homomorphism of group schemes. -/
def GroupSchemeHomOver.baseChangeHom (f : GroupSchemeHomOver G H) :
    GroupSchemeHomOver (G.baseChange g) (H.baseChange g) where
  toHom := pullback.map G.hom g H.hom g f.toHom (𝟙 T) (𝟙 S)
    (by simp [f.hom_over]) (by simp)
  hom_over := by
    show _ ≫ pullback.snd H.hom g = pullback.snd G.hom g
    rw [pullback.lift_snd, Category.comp_id]
  map_one := by
    apply pullback.hom_ext
    · try over_dsimp
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
        CommGroupSchemeOver.baseChange_one_comp_fst, Category.assoc, f.map_one,
        CommGroupSchemeOver.baseChange_one_comp_fst]
    · try over_dsimp
      rw [Category.assoc, pullback.lift_snd, Category.comp_id]
      show (G.baseChange g).one ≫ (G.baseChange g).hom = _
      rw [(G.baseChange g).one_hom]
      exact ((H.baseChange g).one_hom).symm
  map_mul := by
    apply pullback.hom_ext
    · try over_dsimp
      simp only [Category.assoc, pullback.lift_fst,
        CommGroupSchemeOver.baseChange_mul_comp_fst_assoc, f.map_mul,
        CommGroupSchemeOver.baseChange_mul_comp_fst]
      simp only [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp [prodMap]
    · try over_dsimp
      simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [show (G.baseChange g).mul ≫ pullback.snd G.hom g
            = pullback.fst (pullback.snd G.hom g) (pullback.snd G.hom g) ≫ pullback.snd G.hom g
          from (G.baseChange g).mul_hom,
        show (H.baseChange g).mul ≫ pullback.snd H.hom g
            = pullback.fst (pullback.snd H.hom g) (pullback.snd H.hom g) ≫ pullback.snd H.hom g
          from (H.baseChange g).mul_hom]
      simp [prodMap]

/-- The base change of an isomorphism of group schemes. -/
def GroupSchemeIsoOver.baseChangeIso (e : GroupSchemeIsoOver G H) :
    GroupSchemeIsoOver (G.baseChange g) (H.baseChange g) where
  toGroupSchemeHomOver := e.toGroupSchemeHomOver.baseChangeHom g
  isIso_toHom := by
    dsimp [GroupSchemeHomOver.baseChangeHom]
    exact ⟨pullback.map H.hom g G.hom g (inv e.toHom) (𝟙 T) (𝟙 S)
      (by rw [Category.comp_id, IsIso.eq_inv_comp]; exact e.hom_over) (by simp),
      by apply pullback.hom_ext <;> simp, by apply pullback.hom_ext <;> simp⟩

end Functoriality

/-! ### The vector group is compatible with base change -/

namespace VectorGroup

variable (n : Type u)

/-- The canonical morphism `𝔸(n; T) ⟶ 𝔸(n; S)` over `g : T ⟶ S` preserves the
zero section. -/
lemma zero_comp_map (g : T ⟶ S) : zero n T ≫ AffineSpace.map n g = g ≫ zero n S := by
  refine hom_ext ?_ ?_
  · simp [zero]
  · intro i
    simp [zero, Scheme.Hom.comp_app]

/-- **The canonical morphism `𝔸(n; T) ⟶ 𝔸(n; S)` is additive.**  Together with
`AlgebraicGeometry.AffineSpace.isPullback_map` this says that the vector group
is compatible with base change as a *group* scheme, not merely as a scheme. -/
lemma add_comp_map (g : T ⟶ S) :
    add n T ≫ AffineSpace.map n g
      = pullback.map (proj n T) (proj n T) (proj n S) (proj n S)
          (AffineSpace.map n g) (AffineSpace.map n g) g
          (by simp) (by simp) ≫ add n S := by
  refine hom_ext ?_ ?_
  · simp only [Category.assoc, AffineSpace.map_over, add_proj_assoc, add_proj]
    simp
  · intro i
    rw [appTop_comp_add]
    simp only [pullback.lift_fst, pullback.lift_snd, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.map_appTop_coord, add, homOfVector_appTop_coord]

/-- **The vector group is compatible with base change.**

The base change of `V(O_S^n) = 𝔸(n; S)` along `g : T ⟶ S` is `V(O_T^n)`, as
group schemes over `T`; the comparison morphism is the canonical one coming
from Mathlib's `AffineSpace.isPullback_map`. -/
def baseChangeIso (g : T ⟶ S) :
    GroupSchemeIsoOver (affineSpaceGroup n T) ((affineSpaceGroup n S).baseChange g) where
  toHom := (AffineSpace.isPullback_map (n := n) g).isoPullback.hom
  hom_over := (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_snd
  map_one := by
    apply pullback.hom_ext
    · have hone : ((affineSpaceGroup n S).baseChange g).one ≫ pullback.fst (proj n S) g
          = g ≫ zero n S :=
        CommGroupSchemeOver.baseChange_one_comp_fst _ _
      dsimp only [affineSpaceGroup_hom, affineSpaceGroup_one]
      rw [Category.assoc, (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_fst, hone]
      exact zero_comp_map n g
    · dsimp only [affineSpaceGroup_hom, affineSpaceGroup_one]
      rw [Category.assoc, (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_snd,
        zero_proj]
      exact ((affineSpaceGroup n S).baseChange g).one_hom.symm
  map_mul := by
    apply pullback.hom_ext
    · have hmul : ((affineSpaceGroup n S).baseChange g).mul ≫ pullback.fst (proj n S) g
          = pullback.map (pullback.snd (proj n S) g) (pullback.snd (proj n S) g)
              (proj n S) (proj n S) (pullback.fst (proj n S) g) (pullback.fst (proj n S) g) g
              pullback.condition.symm pullback.condition.symm ≫ add n S :=
        CommGroupSchemeOver.baseChange_mul_comp_fst _ _
      dsimp only [affineSpaceGroup_hom, affineSpaceGroup_mul]
      simp only [Category.assoc, (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_fst,
        hmul, add_comp_map n g]
      simp only [← Category.assoc]
      refine congrArg (· ≫ add n S) ?_
      apply pullback.hom_ext <;>
        simp [prodMap, (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_fst]
    · dsimp only [affineSpaceGroup_hom, affineSpaceGroup_mul]
      simp only [Category.assoc,
        (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_snd, add_proj]
      rw [show ((affineSpaceGroup n S).baseChange g).mul ≫ pullback.snd (proj n S) g
            = pullback.fst (pullback.snd (proj n S) g) (pullback.snd (proj n S) g)
                ≫ pullback.snd (proj n S) g
          from ((affineSpaceGroup n S).baseChange g).mul_hom]
      simp [prodMap, (AffineSpace.isPullback_map (n := n) g).isoPullback_hom_snd]
  isIso_toHom := inferInstance

end VectorGroup

/-! ### The vector group is compatible with products -/

namespace VectorGroup

variable {n m : Type u}

/-- Reindexing along `i : m → n` preserves the zero section: the canonical
morphism `𝔸(n; S) ⟶ 𝔸(m; S)` sends `0` to `0`. -/
@[reassoc]
lemma zero_comp_reindex (i : m → n) (S : Scheme.{u}) :
    zero n S ≫ AffineSpace.reindex i S = zero m S := by
  refine hom_ext ?_ ?_
  · simp [zero]
  · intro j
    simp [zero]

/-- **Reindexing is additive.**  The canonical morphism
`𝔸(n; S) ⟶ 𝔸(m; S)` attached to `i : m → n` is a homomorphism of vector
groups; this is the linear map `O_S^n → O_S^m` induced by `i`. -/
lemma add_comp_reindex (i : m → n) (S : Scheme.{u}) :
    add n S ≫ AffineSpace.reindex i S
      = pullback.map (proj n S) (proj n S) (proj m S) (proj m S)
          (AffineSpace.reindex i S) (AffineSpace.reindex i S) (𝟙 S)
          (by simp) (by simp) ≫ add m S := by
  refine hom_ext ?_ ?_
  · simp only [Category.assoc, AffineSpace.reindex_over, add_proj]
    simp
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      add, homOfVector_appTop_coord, appTop_comp_add]
    simp

/-- The comparison morphism `𝔸(n ⊕ m; S) ⟶ 𝔸(n; S) ×_S 𝔸(m; S)`, given by the
two reindexings along the inclusions of the summands. -/
def sumToProd (n m : Type u) (S : Scheme.{u}) :
    𝔸(n ⊕ m; S) ⟶ Limits.pullback (proj n S) (proj m S) :=
  pullback.lift (AffineSpace.reindex Sum.inl S) (AffineSpace.reindex Sum.inr S)
    (by rw [AffineSpace.reindex_over, AffineSpace.reindex_over])

@[reassoc (attr := simp)]
lemma sumToProd_fst (n m : Type u) (S : Scheme.{u}) :
    sumToProd n m S ≫ pullback.fst (proj n S) (proj m S) = AffineSpace.reindex Sum.inl S :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma sumToProd_snd (n m : Type u) (S : Scheme.{u}) :
    sumToProd n m S ≫ pullback.snd (proj n S) (proj m S) = AffineSpace.reindex Sum.inr S :=
  pullback.lift_snd _ _ _

/-- The inverse comparison morphism `𝔸(n; S) ×_S 𝔸(m; S) ⟶ 𝔸(n ⊕ m; S)`,
given on coordinates by the coordinates of the two projections. -/
def prodToSum (n m : Type u) (S : Scheme.{u}) :
    Limits.pullback (proj n S) (proj m S) ⟶ 𝔸(n ⊕ m; S) :=
  homOfVector (pullback.fst (proj n S) (proj m S) ≫ proj n S)
    (Sum.elim (fun i => (pullback.fst (proj n S) (proj m S)).appTop (coord S i))
      (fun j => (pullback.snd (proj n S) (proj m S)).appTop (coord S j)))

@[reassoc (attr := simp)]
lemma prodToSum_proj (n m : Type u) (S : Scheme.{u}) :
    prodToSum n m S ≫ proj (n ⊕ m) S
      = pullback.fst (proj n S) (proj m S) ≫ proj n S := by
  simp [prodToSum]

lemma prodToSum_comp_sumToProd (n m : Type u) (S : Scheme.{u}) :
    prodToSum n m S ≫ sumToProd n m S = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sumToProd_fst, Category.id_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.reindex_over, prodToSum_proj]
    · intro i
      simp [prodToSum]
  · rw [Category.assoc, sumToProd_snd, Category.id_comp]
    refine hom_ext ?_ ?_
    · rw [Category.assoc, AffineSpace.reindex_over, prodToSum_proj, pullback.condition]
    · intro j
      simp [prodToSum]

lemma sumToProd_comp_prodToSum (n m : Type u) (S : Scheme.{u}) :
    sumToProd n m S ≫ prodToSum n m S = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, prodToSum_proj, ← Category.assoc, sumToProd_fst,
      AffineSpace.reindex_over, Category.id_comp]
  · have key : ∀ k : n ⊕ m,
        (sumToProd n m S).appTop ((prodToSum n m S).appTop (coord S k)) = coord S k := by
      rintro (i | j)
      · rw [prodToSum, homOfVector_appTop_coord, Sum.elim_inl, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, sumToProd_fst, AffineSpace.reindex_appTop_coord]
      · rw [prodToSum, homOfVector_appTop_coord, Sum.elim_inr, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, sumToProd_snd, AffineSpace.reindex_appTop_coord]
    intro k
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, key k]
    simp

instance isIso_sumToProd (n m : Type u) (S : Scheme.{u}) : IsIso (sumToProd n m S) :=
  ⟨prodToSum n m S, sumToProd_comp_prodToSum n m S, prodToSum_comp_sumToProd n m S⟩

/-- **Reindexing as a homomorphism of vector groups.**  A map `i : m → n` of
index sets induces a homomorphism `V(O_S^n) ⟶ V(O_S^m)` of vector groups; this
is the linear map of finite free modules induced by `i`. -/
def reindexHom (i : m → n) (S : Scheme.{u}) :
    GroupSchemeHomOver (affineSpaceGroup n S) (affineSpaceGroup m S) where
  toHom := AffineSpace.reindex i S
  hom_over := AffineSpace.reindex_over i S
  map_one := zero_comp_reindex i S
  map_mul := add_comp_reindex i S

/-- **The vector group is compatible with products.**

`V(O_S^{n ⊕ m}) = 𝔸(n ⊕ m; S)` is the product of `𝔸(n; S)` and `𝔸(m; S)` as
group schemes over `S`; i.e. `V(M ⊕ N) ≅ V(M) ×_S V(N)` for finite free
modules.  This is the "products" clause of §1 of the round. -/
def prodIso (n m : Type u) (S : Scheme.{u}) :
    GroupSchemeIsoOver (affineSpaceGroup (n ⊕ m) S)
      ((affineSpaceGroup n S).prod (affineSpaceGroup m S)) where
  toGroupSchemeHomOver := (reindexHom Sum.inl S).lift (reindexHom Sum.inr S)
  isIso_toHom := isIso_sumToProd n m S

end VectorGroup

/-! ### The intrinsic class of vector groups -/

/-- **Vectorial group scheme (intrinsic definition).**

`G` is a vector group over `S` if it is isomorphic, *as a group scheme over
`S`*, to the actual vector group `V(O_S^n) = 𝔸(n; S)` of a finite-rank free
module.  This replaces the arbitrary parameter
`Vec : CommGroupSchemeOver S → Prop` of
`RequestProject/Crystalline/DieudonneCrystalBoundaries.lean` by the class
Messing's universal vector extension actually uses. -/
def IsVectorGroup (G : CommGroupSchemeOver S) : Prop :=
  ∃ n : Type u, Finite n ∧ Nonempty (GroupSchemeIsoOver G (VectorGroup.affineSpaceGroup n S))

/-- The vector group `V(O_S^n)` of a finite-rank free module is a vector
group. -/
theorem isVectorGroup_affineSpaceGroup (n : Type u) [Finite n] (S : Scheme.{u}) :
    IsVectorGroup (VectorGroup.affineSpaceGroup n S) :=
  ⟨n, ‹Finite n›, ⟨GroupSchemeIsoOver.refl _⟩⟩

/-- `𝔾ₐ` is a vector group. -/
theorem isVectorGroup_Ga (S : Scheme.{u}) : IsVectorGroup (VectorGroup.Ga S) :=
  isVectorGroup_affineSpaceGroup _ S

/-- **Vector groups are stable under base change.** -/
theorem IsVectorGroup.baseChange {G : CommGroupSchemeOver S} (hG : IsVectorGroup G)
    (g : T ⟶ S) : IsVectorGroup (G.baseChange g) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  exact ⟨n, hn, ⟨(e.baseChangeIso g).trans (VectorGroup.baseChangeIso n g).symm⟩⟩

/-- **Vectoriality descends along an isomorphism of bases.**

If `g : T ⟶ S` is an isomorphism and the actual base change `G_T` is a
vector group, then `G` is a vector group.  The comparison is the composite

`G ⟶ G_T ⟶ 𝔸(n;T) ⟶ 𝔸(n;S)`

of the inverse pullback projection, the given group-scheme isomorphism, and
the affine-space map induced by `g`.  The proof checks the multiplication
square on the actual fibre products; it is not merely transport of the
underlying schemes. -/
theorem IsVectorGroup.of_baseChange_isIso
    {G : CommGroupSchemeOver S} (g : T ⟶ S) [IsIso g]
    (hG : IsVectorGroup (G.baseChange g)) : IsVectorGroup G := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  letI := hn
  haveI : IsIso (AffineSpace.map n g) :=
    ⟨⟨AffineSpace.map n (inv g), by
        rw [← AffineSpace.map_comp, IsIso.hom_inv_id, AffineSpace.map_id],
      by rw [← AffineSpace.map_comp, IsIso.inv_hom_id, AffineSpace.map_id]⟩⟩
  let q : G.carrier ⟶ 𝔸(n; S) :=
    inv (pullback.fst G.hom g) ≫ e.toHom ≫ AffineSpace.map n g
  have hq : q ≫ VectorGroup.proj n S = G.hom := by
    dsimp only [q]
    simp only [Category.assoc, AffineSpace.map_over]
    change inv (pullback.fst G.hom g) ≫
      (e.toHom ≫ (VectorGroup.affineSpaceGroup n T).hom) ≫ g = G.hom
    rw [e.hom_over]
    change inv (pullback.fst G.hom g) ≫ pullback.snd G.hom g ≫ g = G.hom
    rw [← Category.assoc, pullback_inv_fst_snd_of_right_isIso, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  refine ⟨n, hn, ⟨{
    toHom := q
    hom_over := hq
    map_one := ?_
    map_mul := ?_
    isIso_toHom := by dsimp only [q]; infer_instance }⟩⟩
  · dsimp only [q]
    rw [← Category.assoc, ← Category.assoc]
    have h₁ : G.one ≫ inv (pullback.fst G.hom g) =
        inv g ≫ (G.baseChange g).one := by
      rw [IsIso.comp_inv_eq, Category.assoc,
        CommGroupSchemeOver.baseChange_one_comp_fst]
      simp
    rw [h₁]
    simp only [Category.assoc]
    rw [← Category.assoc (G.baseChange g).one e.toHom (AffineSpace.map n g),
      e.map_one]
    change inv g ≫ VectorGroup.zero n T ≫ AffineSpace.map n g =
      VectorGroup.zero n S
    rw [VectorGroup.zero_comp_map, ← Category.assoc, IsIso.inv_hom_id,
      Category.id_comp]
  · dsimp only [q]
    let a : G.carrier ⟶ (G.baseChange g).carrier :=
      inv (pullback.fst G.hom g)
    have ha : a ≫ (G.baseChange g).hom = G.hom ≫ inv g := by
      dsimp only [a]
      exact pullback_inv_fst_snd_of_right_isIso G.hom g
    let aa : sqOver G.hom ⟶ sqOver (G.baseChange g).hom :=
      pullback.lift
        (pullback.fst G.hom G.hom ≫ a)
        (pullback.snd G.hom G.hom ≫ a)
        (by
          simp only [Category.assoc, ha]
          simpa only [Category.assoc] using!
            congrArg (fun k => k ≫ inv g) (pullback.condition :
              pullback.fst G.hom G.hom ≫ G.hom =
                pullback.snd G.hom G.hom ≫ G.hom))
    have hmul_a : G.mul ≫ a = aa ≫ (G.baseChange g).mul := by
      apply (cancel_mono (pullback.fst G.hom g)).1
      have haa : aa ≫
          pullback.map (G.baseChange g).hom (G.baseChange g).hom G.hom G.hom
            (pullback.fst G.hom g) (pullback.fst G.hom g) g
            (by simp [pullback.condition]) (by simp [pullback.condition]) = 𝟙 _ := by
        apply pullback.hom_ext <;>
          simp [aa, a]
      have hleft : (G.mul ≫ a) ≫ pullback.fst G.hom g = G.mul := by
        simp [a, Category.assoc]
      have hright : (aa ≫ (G.baseChange g).mul) ≫ pullback.fst G.hom g = G.mul := by
        rw [Category.assoc, CommGroupSchemeOver.baseChange_mul_comp_fst,
          ← Category.assoc, haa, Category.id_comp]
      exact hleft.trans hright.symm
    let cc : sqOver (VectorGroup.proj n T) ⟶ sqOver (VectorGroup.proj n S) :=
      pullback.map (VectorGroup.proj n T) (VectorGroup.proj n T)
        (VectorGroup.proj n S) (VectorGroup.proj n S)
        (AffineSpace.map n g) (AffineSpace.map n g) g
        (by simp [AffineSpace.map_over]) (by simp [AffineSpace.map_over])
    have hcc : VectorGroup.add n T ≫ AffineSpace.map n g =
        cc ≫ VectorGroup.add n S := by
      exact VectorGroup.add_comp_map n g
    have hprod : aa ≫
        prodMap (G := G.baseChange g) (H := VectorGroup.affineSpaceGroup n T)
          e.hom_over ≫ cc =
        prodMap (G := G) (H := VectorGroup.affineSpaceGroup n S) hq := by
      apply pullback.hom_ext <;>
        simp [aa, cc, a, q, prodMap]
    change G.mul ≫
        (inv (pullback.fst G.hom g) ≫ e.toHom ≫ AffineSpace.map n g) =
      prodMap (G := G) (H := VectorGroup.affineSpaceGroup n S) hq ≫
        VectorGroup.add n S
    calc
      G.mul ≫ (inv (pullback.fst G.hom g) ≫ e.toHom ≫ AffineSpace.map n g) =
          (G.mul ≫ a) ≫ e.toHom ≫ AffineSpace.map n g := by
            simp [a, Category.assoc]
      _ = (aa ≫ (G.baseChange g).mul) ≫ e.toHom ≫ AffineSpace.map n g := by
            rw [hmul_a]
      _ = aa ≫ ((G.baseChange g).mul ≫ e.toHom) ≫ AffineSpace.map n g := by
            simp only [Category.assoc]
      _ = aa ≫ (prodMap e.hom_over ≫ VectorGroup.add n T) ≫
            AffineSpace.map n g := by
            rw [e.map_mul]
            simp only [VectorGroup.affineSpaceGroup_mul]
      _ = aa ≫ prodMap e.hom_over ≫
            (VectorGroup.add n T ≫ AffineSpace.map n g) := by
            simp only [Category.assoc]
      _ = aa ≫ prodMap e.hom_over ≫ cc ≫ VectorGroup.add n S := by
            rw [hcc]
      _ = prodMap (G := G) (H := VectorGroup.affineSpaceGroup n S) hq ≫
            VectorGroup.add n S := by
            simpa only [Category.assoc] using!
              congrArg (fun z => z ≫ VectorGroup.add n S) hprod

/-- **Vector groups are stable under products.** -/
theorem IsVectorGroup.prod {G H : CommGroupSchemeOver S} (hG : IsVectorGroup G)
    (hH : IsVectorGroup H) : IsVectorGroup (G.prod H) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hG
  obtain ⟨m, hm, ⟨e'⟩⟩ := hH
  haveI := hn; haveI := hm
  exact ⟨n ⊕ m, inferInstance, ⟨(e.prodMapIso e').trans (VectorGroup.prodIso n m S).symm⟩⟩

/-- Being a vector group is invariant under an actual isomorphism of group
schemes over the same base. -/
theorem IsVectorGroup.of_iso {G H : CommGroupSchemeOver S}
    (e : GroupSchemeIsoOver G H) (hH : IsVectorGroup H) : IsVectorGroup G := by
  obtain ⟨n, hn, ⟨eH⟩⟩ := hH
  exact ⟨n, hn, ⟨e.trans eH⟩⟩

/-- **A Zariski-local variant.**  `G` is locally a vector group if its base
changes along the members of some open cover of `S` are vector groups.  This is
the notion appropriate to a *locally* free module; the global notion implies
it. -/
def IsVectorGroupLocally (G : CommGroupSchemeOver S) : Prop :=
  ∃ 𝒰 : Scheme.OpenCover.{u, u} S, ∀ i, IsVectorGroup (G.baseChange (𝒰.f i))

/-- **A locally free vector group over a local affine base is globally
free.**

For an open cover of `Spec R`, choose a member meeting the closed point.  Every
point of the local spectrum specializes to the closed point, so that member's
open range is all of `Spec R`; its structural open immersion is therefore an
isomorphism.  Vectoriality then descends along that base isomorphism by
`IsVectorGroup.of_baseChange_isIso`.

This is the local-ring case of `LocallyFreeVectorGroupsAreFree`; it does not
assert the false statement over an arbitrary base. -/
theorem IsVectorGroupLocally.isVectorGroup_of_isLocalRing
    {R : CommRingCat.{u}} [IsLocalRing R]
    {G : CommGroupSchemeOver (Spec R)} (hG : IsVectorGroupLocally G) :
    IsVectorGroup G := by
  obtain ⟨𝒰, h𝒰⟩ := hG
  obtain ⟨i, y, hy⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint R)
  have hclosed : IsLocalRing.closedPoint R ∈ Set.range (𝒰.f i) := ⟨y, hy⟩
  have hrange : (𝒰.f i).opensRange = ⊤ := by
    rw [eq_top_iff]
    intro x _hx
    exact (IsLocalRing.specializes_closedPoint x).mem_open
      (𝒰.f i).opensRange.2 hclosed
  letI : IsIso (𝒰.f i) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top (𝒰.f i) hrange
  exact IsVectorGroup.of_baseChange_isIso (𝒰.f i) (h𝒰 i)

/-- Being a finite locally free vector group is invariant under an actual
isomorphism of group schemes over the same base. -/
theorem IsVectorGroupLocally.of_iso {G H : CommGroupSchemeOver S}
    (e : GroupSchemeIsoOver G H) (hH : IsVectorGroupLocally H) :
    IsVectorGroupLocally G := by
  obtain ⟨𝒰, h𝒰⟩ := hH
  exact ⟨𝒰, fun i ↦ IsVectorGroup.of_iso (e.baseChangeIso (𝒰.f i)) (h𝒰 i)⟩

/-- A vector group is locally a vector group. -/
theorem IsVectorGroup.isVectorGroupLocally {G : CommGroupSchemeOver S}
    (hG : IsVectorGroup G) : IsVectorGroupLocally G :=
  ⟨S.affineCover, fun _ => hG.baseChange _⟩

end VasiuICM
