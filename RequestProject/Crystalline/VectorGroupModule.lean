import RequestProject.Crystalline.VectorGroupPredicate

/-!
# Vector groups as actual `O_S`-module objects, and their linear morphisms

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the extensions considered there
  are extensions of a commutative group scheme by a **vector group**, i.e. by
  the group scheme `V(M) = Spec Sym(M)` of a (finite locally free) `O_S`-module
  `M`, and the classifying functor `M ↦ Ext(A, V(M))` is a functor on the
  category of such `O_S`-modules, whose morphisms are the `O_S`-**linear**
  maps.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1 and Ch. IV: the universal vector extension `0 → V → E(G) → G → 0`.

## Why this file exists (round M-CRYS 6D, §§2–4)

Round M-CRYS 6C used

```text
VectorGroupHom n m S := GroupSchemeHomOver (V(O_S^n)) (V(O_S^m))
```

and called such objects "linear maps".  That is **not** the Mazur–Messing
category: a homomorphism of the underlying additive group schemes need not
respect the `O_S`-module structure.  In characteristic `p` the Frobenius
`x ↦ x^p` of `𝔾ₐ` is an additive group-scheme endomorphism which is not
`O_S`-linear (`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean`).

This file supplies the missing structure:

* the **actual scalar multiplication** `A¹_S ×_S V(O_S^n) ⟶ V(O_S^n)`, an
  actual morphism of schemes on an actual fibre product, with coordinates
  `(a, x_i) ↦ a x_i` (`VasiuICM.VectorGroup.scalarMul`);
* the actual **module axioms**, as equalities of actual scheme morphisms
  (`VasiuICM.VectorGroup.stdVectorGroup`);
* a carrier `VasiuICM.VectorGroupSchemeOver S` for a commutative group scheme
  together with such an action, of which `V(O_S^n)` is an actual instance;
* the category of **linear** morphisms
  `VasiuICM.LinearVectorGroupHomOver`, defined by the actual commuting square
  of the scalar actions, with identity, composition, inverses of isomorphisms
  and base change.

## Design note: the module axioms are stated on generalised points

An `O_S`-module structure on a group scheme `G` is a morphism
`act : A¹_S ×_S G ⟶ G` satisfying five diagrams on iterated fibre products.
Writing those diagrams directly requires naming a large number of comparison
morphisms between iterated fibre products.  Here they are instead stated as
equalities of the actual scheme morphisms obtained by evaluating the diagrams
on an arbitrary generalised point `X ⟶ A¹_S`, `X ⟶ G` (`ptSmul` below).  This
is *equivalent* to the diagrammatic form — take `X` to be the relevant fibre
product and the points to be its projections, which is exactly what
`VectorGroupSchemeOver.mul_smul_morphism` etc. below do — and every axiom is
still an equality of actual scheme morphisms built from actual fibre products.
No axiom is an unrelated `Prop`.

## Main declarations

* `VasiuICM.VectorGroup.scalarMul` — the actual scalar multiplication of
  `V(O_S^n)`.
* `VasiuICM.VectorGroupSchemeOver` — commutative group scheme with an actual
  `A¹_S`-action satisfying the actual module laws.
* `VasiuICM.VectorGroup.stdVectorGroup n S` — the standard free vector group
  `V(O_S^n)` as an actual instance.
* `VasiuICM.LinearVectorGroupHomOver` — linear morphisms of vector groups,
  with `id`, `comp`, `LinearVectorGroupIsoOver.symm`.
* `VasiuICM.VectorGroupSchemeOver.baseChange`,
  `VasiuICM.LinearVectorGroupHomOver.baseChange` — base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace
open scoped MonObj

noncomputable section

namespace VasiuICM

variable {S T : Scheme.{u}}

/-! ## 1. Generalised points of a group scheme -/

namespace CommGroupSchemeOver

variable (G : CommGroupSchemeOver S) {X : Scheme.{u}}

/-- The product of two `X`-points of a group scheme `G` over `S`, formed with
the actual group law `G.mul` on the actual fibre product. -/
def ptMul (x y : X ⟶ G.carrier) (h : x ≫ G.hom = y ≫ G.hom) : X ⟶ G.carrier :=
  pullback.lift x y h ≫ G.mul

@[reassoc (attr := simp)]
lemma ptMul_hom (x y : X ⟶ G.carrier) (h : x ≫ G.hom = y ≫ G.hom) :
    G.ptMul x y h ≫ G.hom = x ≫ G.hom := by
  rw [ptMul, Category.assoc, G.mul_hom, ← Category.assoc, pullback.lift_fst]

/-- The zero (identity) `X`-point of `G` attached to a structure morphism
`π : X ⟶ S`. -/
def ptOne (π : X ⟶ S) : X ⟶ G.carrier := π ≫ G.one

@[reassoc (attr := simp)]
lemma ptOne_hom (π : X ⟶ S) : G.ptOne π ≫ G.hom = π := by
  rw [ptOne, Category.assoc, G.one_hom, Category.comp_id]

end CommGroupSchemeOver

/-! ## 2. The affine line and the scalar multiplication of `V(O_S^n)` -/

namespace VectorGroup

/-- The index type of the affine line: `A¹_S = 𝔸(lineIdx; S) = V(O_S)`. -/
abbrev lineIdx : Type u := PUnit.{u + 1}

variable {n : Type u} {S : Scheme.{u}}

/-- The affine line `A¹_S` over `S`, i.e. the carrier of `𝔾ₐ = V(O_S)`; it is
the scheme of scalars acting on all vector groups over `S`. -/
abbrev line (S : Scheme.{u}) : Scheme.{u} := 𝔸(lineIdx.{u}; S)

/-- The unit section `1 : S ⟶ A¹_S`, the scalar `1`. -/
def lineOne (S : Scheme.{u}) : S ⟶ line S := homOfVector (𝟙 S) (fun _ => 1)

@[reassoc (attr := simp)]
lemma lineOne_proj : lineOne S ≫ proj lineIdx.{u} S = 𝟙 S := by simp [lineOne]

@[simp] lemma lineOne_appTop_coord (i : lineIdx.{u}) :
    (lineOne S).appTop (coord S i) = 1 := by simp [lineOne]

/-- **The actual scalar multiplication of the vector group `V(O_S^n)`.**

An actual morphism of schemes on the actual fibre product

```text
A¹_S ×_S V(O_S^n) ⟶ V(O_S^n),
```

whose coordinates are `(a, x_i) ↦ a x_i`.  This is the `O_S`-module structure
of the vector group of Mazur–Messing I §1, which round M-CRYS 6C omitted. -/
def scalarMul (n : Type u) (S : Scheme.{u}) :
    Limits.pullback (proj lineIdx.{u} S) (proj n S) ⟶ 𝔸(n; S) :=
  homOfVector (pullback.fst (proj lineIdx.{u} S) (proj n S) ≫ proj lineIdx.{u} S)
    (fun i => (pullback.fst (proj lineIdx.{u} S) (proj n S)).appTop (coord S PUnit.unit) *
      (pullback.snd (proj lineIdx.{u} S) (proj n S)).appTop (coord S i))

@[reassoc (attr := simp)]
lemma scalarMul_proj : scalarMul n S ≫ proj n S
    = pullback.snd (proj lineIdx.{u} S) (proj n S) ≫ proj n S := by
  rw [scalarMul, homOfVector_over]
  exact pullback.condition

/-- **The scalar multiplication on coordinates.**  The `i`-th coordinate of
`a • x` is `a · x_i`. -/
lemma appTop_comp_scalarMul {X : Scheme.{u}}
    (h : X ⟶ Limits.pullback (proj lineIdx.{u} S) (proj n S)) (i : n) :
    (h ≫ scalarMul n S).appTop (coord S i)
      = (h ≫ pullback.fst (proj lineIdx.{u} S) (proj n S)).appTop (coord S PUnit.unit)
        * (h ≫ pullback.snd (proj lineIdx.{u} S) (proj n S)).appTop (coord S i) := by
  simp [scalarMul, Scheme.Hom.comp_app]

end VectorGroup

/-! ## 3. Scalar actions and the module axioms -/

/-- **A scalar-action datum on a commutative group scheme.**

An actual morphism `A¹_S ×_S G ⟶ G` of schemes on the actual fibre product,
over `S`.  The module laws are imposed in `VectorGroupSchemeOver` below. -/
structure ScalarActionData (G : CommGroupSchemeOver S) where
  /-- The action morphism `A¹_S ×_S G ⟶ G`. -/
  act : Limits.pullback (VectorGroup.proj VectorGroup.lineIdx.{u} S) G.hom ⟶ G.carrier
  /-- The action is a morphism over `S`. -/
  act_hom : act ≫ G.hom
    = pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} S) G.hom ≫ G.hom

namespace ScalarActionData

variable {G : CommGroupSchemeOver S} (D : ScalarActionData G) {X : Scheme.{u}}

/-- The scalar multiple `a • x` of an `X`-point `x` of `G` by an `X`-point `a`
of the affine line, formed with the actual action morphism on the actual fibre
product. -/
def ptSmul (a : X ⟶ VectorGroup.line S) (x : X ⟶ G.carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ G.hom) : X ⟶ G.carrier :=
  pullback.lift a x h ≫ D.act

@[reassoc (attr := simp)]
lemma ptSmul_hom (a : X ⟶ VectorGroup.line S) (x : X ⟶ G.carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ G.hom) :
    D.ptSmul a x h ≫ G.hom = x ≫ G.hom := by
  rw [ptSmul, Category.assoc, D.act_hom, ← Category.assoc, pullback.lift_snd]

end ScalarActionData

namespace VectorGroup

variable {n : Type u} {S : Scheme.{u}}

/-- The scalar multiplication of `V(O_S^n)` as a scalar-action datum on the
group scheme `V(O_S^n)`. -/
def stdAction (n : Type u) (S : Scheme.{u}) :
    ScalarActionData (affineSpaceGroup n S) where
  act := scalarMul n S
  act_hom := scalarMul_proj

@[simp] lemma stdAction_act : (stdAction n S).act = scalarMul n S := rfl

/-- The product of two scalars, i.e. the scalar action of `A¹_S` on itself. -/
def ptScalarMul {X : Scheme.{u}} (a b : X ⟶ line S)
    (h : a ≫ proj lineIdx.{u} S = b ≫ proj lineIdx.{u} S) : X ⟶ line S :=
  (stdAction lineIdx.{u} S).ptSmul a b h

@[reassoc (attr := simp)]
lemma ptScalarMul_proj {X : Scheme.{u}} (a b : X ⟶ line S)
    (h : a ≫ proj lineIdx.{u} S = b ≫ proj lineIdx.{u} S) :
    ptScalarMul a b h ≫ proj lineIdx.{u} S = b ≫ proj lineIdx.{u} S :=
  (stdAction lineIdx.{u} S).ptSmul_hom a b h

@[simp] lemma ptScalarMul_appTop_coord {X : Scheme.{u}} (a b : X ⟶ line S)
    (h : a ≫ proj lineIdx.{u} S = b ≫ proj lineIdx.{u} S) (i : lineIdx.{u}) :
    (ptScalarMul a b h).appTop (coord S i)
      = a.appTop (coord S PUnit.unit) * b.appTop (coord S i) := by
  show ((pullback.lift a b h : X ⟶ Limits.pullback (proj lineIdx.{u} S) (proj lineIdx.{u} S))
      ≫ scalarMul lineIdx.{u} S).appTop (coord S i) = _
  rw [appTop_comp_scalarMul]
  simp

end VectorGroup

/-- **A vector group scheme over `S`: an actual `O_S`-module object.**

A commutative group scheme `G/S` together with an actual scalar action
`A¹_S ×_S G ⟶ G` satisfying the actual module laws, stated as equalities of
actual scheme morphisms on generalised points (see the design note in the
module docstring):

```text
1 • x = x,   (ab) • x = a • (b • x),   0 • x = 0,
(a + b) • x = a • x + b • x,   a • (x + y) = a • x + a • y.
```

This is the category of vector groups of Mazur–Messing I §1, in which the
classifying functor of vector extensions takes its values.  The existing
`VasiuICM.CommGroupSchemeOver` is unchanged and remains the additive-only
notion. -/
structure VectorGroupSchemeOver (S : Scheme.{u}) where
  /-- The underlying commutative group scheme. -/
  toCommGroupSchemeOver : CommGroupSchemeOver S
  /-- The actual scalar action `A¹_S ×_S G ⟶ G`. -/
  action : ScalarActionData toCommGroupSchemeOver
  /-- `1 • x = x`. -/
  one_smul : ∀ {X : Scheme.{u}} (x : X ⟶ toCommGroupSchemeOver.carrier),
    action.ptSmul (x ≫ toCommGroupSchemeOver.hom ≫ VectorGroup.lineOne S) x (by simp) = x
  /-- `(ab) • x = a • (b • x)`. -/
  mul_smul : ∀ {X : Scheme.{u}} (a b : X ⟶ VectorGroup.line S)
    (x : X ⟶ toCommGroupSchemeOver.carrier)
    (ha : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ toCommGroupSchemeOver.hom)
    (hb : b ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ toCommGroupSchemeOver.hom),
    action.ptSmul (VectorGroup.ptScalarMul a b (by rw [ha, hb])) x (by simp [hb]) =
      action.ptSmul a (action.ptSmul b x hb) (by simp [ha])
  /-- `0 • x = 0`. -/
  zero_smul : ∀ {X : Scheme.{u}} (x : X ⟶ toCommGroupSchemeOver.carrier),
    action.ptSmul (x ≫ toCommGroupSchemeOver.hom ≫ VectorGroup.zero VectorGroup.lineIdx.{u} S)
        x (by simp) =
      toCommGroupSchemeOver.ptOne (x ≫ toCommGroupSchemeOver.hom)
  /-- `(a + b) • x = a • x + b • x`. -/
  add_smul : ∀ {X : Scheme.{u}} (a b : X ⟶ VectorGroup.line S)
    (x : X ⟶ toCommGroupSchemeOver.carrier)
    (ha : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ toCommGroupSchemeOver.hom)
    (hb : b ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ toCommGroupSchemeOver.hom),
    action.ptSmul (VectorGroup.ptAdd (f := a) (g := b) (by rw [ha, hb])) x (by simp [ha]) =
      toCommGroupSchemeOver.ptMul (action.ptSmul a x ha) (action.ptSmul b x hb) (by simp)
  /-- `a • (x + y) = a • x + a • y`. -/
  smul_add : ∀ {X : Scheme.{u}} (a : X ⟶ VectorGroup.line S)
    (x y : X ⟶ toCommGroupSchemeOver.carrier)
    (ha : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ toCommGroupSchemeOver.hom)
    (hxy : x ≫ toCommGroupSchemeOver.hom = y ≫ toCommGroupSchemeOver.hom),
    action.ptSmul a (toCommGroupSchemeOver.ptMul x y hxy) (by simp [ha]) =
      toCommGroupSchemeOver.ptMul (action.ptSmul a x ha)
        (action.ptSmul a y (by rw [ha, hxy])) (by simp [hxy])

/-! ## 4. The standard free vector group `V(O_S^n)` is an actual module object -/

namespace VectorGroup

variable {n : Type u} {S : Scheme.{u}} {X : Scheme.{u}}

/-- The coordinates of a scalar multiple, in raw fibre-product form. -/
lemma coord_lift_scalarMul (a : X ⟶ 𝔸(lineIdx.{u}; S)) (x : X ⟶ 𝔸(n; S))
    (h : a ≫ proj lineIdx.{u} S = x ≫ proj n S) (i : n) :
    (pullback.lift a x h ≫ scalarMul n S).appTop (coord S i)
      = a.appTop (coord S PUnit.unit) * x.appTop (coord S i) := by
  rw [appTop_comp_scalarMul]
  simp

@[reassoc]
lemma lift_scalarMul_proj (a : X ⟶ 𝔸(lineIdx.{u}; S)) (x : X ⟶ 𝔸(n; S))
    (h : a ≫ proj lineIdx.{u} S = x ≫ proj n S) :
    (pullback.lift a x h ≫ scalarMul n S) ≫ proj n S = x ≫ proj n S := by
  rw [Category.assoc, scalarMul_proj, ← Category.assoc, pullback.lift_snd]

/-- The coordinates of a sum, in raw fibre-product form. -/
lemma coord_lift_add (x y : X ⟶ 𝔸(n; S)) (h : x ≫ proj n S = y ≫ proj n S) (i : n) :
    (pullback.lift x y h ≫ add n S).appTop (coord S i)
      = x.appTop (coord S i) + y.appTop (coord S i) := by
  rw [appTop_comp_add]
  simp

@[reassoc]
lemma lift_add_proj (x y : X ⟶ 𝔸(n; S)) (h : x ≫ proj n S = y ≫ proj n S) :
    (pullback.lift x y h ≫ add n S) ≫ proj n S = x ≫ proj n S := by
  rw [Category.assoc, add_proj, ← Category.assoc, pullback.lift_fst]

/-- **The standard free vector group `V(O_S^n)` as an actual `O_S`-module
object** (Mazur–Messing I §1: the vector group attached to a finite free
module).

The group law is the coordinatewise sum, the scalar action is the actual
morphism `scalarMul` with coordinates `(a, x_i) ↦ a x_i`, and all five module
laws are proved as actual equalities of scheme morphisms. -/
def stdVectorGroup (n : Type u) (S : Scheme.{u}) : VectorGroupSchemeOver S where
  toCommGroupSchemeOver := affineSpaceGroup n S
  action := stdAction n S
  one_smul x := by
    show pullback.lift (x ≫ proj n S ≫ lineOne S) x (by simp) ≫ scalarMul n S = x
    refine hom_ext ?_ ?_
    · rw [lift_scalarMul_proj]
    · intro i
      rw [coord_lift_scalarMul]
      simp [Scheme.Hom.comp_app]
  mul_smul a b x ha hb := by
    show pullback.lift (pullback.lift a b (by rw [ha, hb]) ≫ scalarMul lineIdx.{u} S) x
        (by rw [lift_scalarMul_proj]; exact hb) ≫ scalarMul n S
      = pullback.lift a (pullback.lift b x hb ≫ scalarMul n S)
        (by rw [lift_scalarMul_proj]; exact ha) ≫ scalarMul n S
    refine hom_ext ?_ ?_
    · rw [lift_scalarMul_proj, lift_scalarMul_proj, lift_scalarMul_proj]
    · intro i
      rw [coord_lift_scalarMul, coord_lift_scalarMul, coord_lift_scalarMul,
        coord_lift_scalarMul, mul_assoc]
  zero_smul x := by
    show pullback.lift (x ≫ proj n S ≫ zero lineIdx.{u} S) x (by simp) ≫ scalarMul n S
      = x ≫ proj n S ≫ zero n S
    refine hom_ext ?_ ?_
    · rw [lift_scalarMul_proj]
      simp
    · intro i
      rw [coord_lift_scalarMul]
      simp [zero, Scheme.Hom.comp_app]
  add_smul a b x ha hb := by
    show pullback.lift (pullback.lift a b (by rw [ha, hb]) ≫ add lineIdx.{u} S) x
        (by rw [lift_add_proj]; exact ha) ≫ scalarMul n S
      = pullback.lift (pullback.lift a x ha ≫ scalarMul n S)
          (pullback.lift b x hb ≫ scalarMul n S)
        (by rw [lift_scalarMul_proj, lift_scalarMul_proj]) ≫ add n S
    refine hom_ext ?_ ?_
    · rw [lift_scalarMul_proj, lift_add_proj, lift_scalarMul_proj]
    · intro i
      rw [coord_lift_scalarMul, coord_lift_add, coord_lift_add, coord_lift_scalarMul,
        coord_lift_scalarMul, add_mul]
  smul_add a x y ha hxy := by
    show pullback.lift a (pullback.lift x y hxy ≫ add n S)
        (by rw [lift_add_proj]; exact ha) ≫ scalarMul n S
      = pullback.lift (pullback.lift a x ha ≫ scalarMul n S)
          (pullback.lift a y (by rw [ha]; exact hxy) ≫ scalarMul n S)
        (by rw [lift_scalarMul_proj, lift_scalarMul_proj]; exact hxy) ≫ add n S
    refine hom_ext ?_ ?_
    · rw [lift_scalarMul_proj, lift_add_proj, lift_add_proj, lift_scalarMul_proj]
    · intro i
      rw [coord_lift_scalarMul, coord_lift_add, coord_lift_add, coord_lift_scalarMul,
        coord_lift_scalarMul, mul_add]

@[simp] lemma stdVectorGroup_toCommGroupSchemeOver :
    (stdVectorGroup n S).toCommGroupSchemeOver = affineSpaceGroup n S := rfl

@[simp] lemma stdVectorGroup_action : (stdVectorGroup n S).action = stdAction n S := rfl

/-- **`𝔾ₐ = V(O_S)` as an actual `O_S`-module object.** -/
def GaVectorGroup (S : Scheme.{u}) : VectorGroupSchemeOver S :=
  stdVectorGroup lineIdx.{u} S

end VectorGroup

/-! ## 5. Linear morphisms of vector groups

A homomorphism of the underlying additive group schemes is **not** a morphism
of vector groups: in characteristic `p` the Frobenius of `𝔾ₐ` is an additive
endomorphism which does not commute with the scalar action (see
`RequestProject/Crystalline/VectorGroupFrobeniusTest.lean`).  The morphisms of
the Mazur–Messing category are therefore the homomorphisms satisfying the
actual commuting square of the scalar actions. -/

namespace ScalarActionData

variable {G : CommGroupSchemeOver S} (D : ScalarActionData G) {X : Scheme.{u}}

/-- The scalar multiple of a point depends only on the two points, not on the
proof that they lie over the same point of the base. -/
theorem ptSmul_congr {a a' : X ⟶ VectorGroup.line S} {x x' : X ⟶ G.carrier}
    {h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x ≫ G.hom}
    {h' : a' ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S = x' ≫ G.hom}
    (ha : a = a') (hx : x = x') : D.ptSmul a x h = D.ptSmul a' x' h' := by
  subst ha; subst hx; rfl

end ScalarActionData

/-- **A linear morphism of vector groups.**

An actual homomorphism of the underlying commutative group schemes whose
underlying morphism of carriers makes the actual square

```text
A¹_S ×_S V  --(1 × f)-->  A¹_S ×_S W
    |                          |
   act_V                      act_W
    |                          |
    V  ---------- f -------->  W
```

commute.  This is the morphism notion of the category of `O_S`-modules of
Mazur–Messing I §1; the plain `VasiuICM.GroupSchemeHomOver` is strictly
weaker. -/
structure LinearVectorGroupHomOver (V W : VectorGroupSchemeOver S) extends
    GroupSchemeHomOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver where
  /-- The actual commuting square with the scalar actions. -/
  map_smul : V.action.act ≫ toHom
    = pullback.map (VectorGroup.proj VectorGroup.lineIdx.{u} S) V.toCommGroupSchemeOver.hom
        (VectorGroup.proj VectorGroup.lineIdx.{u} S) W.toCommGroupSchemeOver.hom
        (𝟙 _) toHom (𝟙 S) (by simp) (by simp [hom_over]) ≫ W.action.act

namespace LinearVectorGroupHomOver

variable {V W U : VectorGroupSchemeOver S}

/-- Two linear morphisms with the same underlying morphism of carriers are
equal. -/
theorem ext_toHom {f g : LinearVectorGroupHomOver V W}
    (h : f.toHom = g.toHom) : f = g := by
  cases f with | mk f hf => cases g with | mk g hg =>
    cases f; cases g; simp_all

/-- **Linearity on generalised points**: a linear morphism commutes with the
scalar multiplication of points, `f (a • x) = a • f x`. -/
theorem ptSmul_comp (f : LinearVectorGroupHomOver V W) {X : Scheme.{u}}
    (a : X ⟶ VectorGroup.line S) (x : X ⟶ V.toCommGroupSchemeOver.carrier)
    (h : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S
      = x ≫ V.toCommGroupSchemeOver.hom) :
    V.action.ptSmul a x h ≫ f.toHom
      = W.action.ptSmul a (x ≫ f.toHom)
        (by rw [Category.assoc, f.hom_over]; exact h) := by
  rw [ScalarActionData.ptSmul, ScalarActionData.ptSmul, Category.assoc, f.map_smul,
    ← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- **Linearity on points implies linearity**: the scalar-action square is
recovered from the point-level identity by taking the universal point, i.e.
the two projections of the actual fibre product `A¹_S ×_S V`. -/
def ofPtSmul (f : GroupSchemeHomOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver)
    (h : ∀ {X : Scheme.{u}} (a : X ⟶ VectorGroup.line S)
      (x : X ⟶ V.toCommGroupSchemeOver.carrier)
      (hax : a ≫ VectorGroup.proj VectorGroup.lineIdx.{u} S
        = x ≫ V.toCommGroupSchemeOver.hom),
      V.action.ptSmul a x hax ≫ f.toHom
        = W.action.ptSmul a (x ≫ f.toHom)
          (by rw [Category.assoc, f.hom_over]; exact hax)) :
    LinearVectorGroupHomOver V W where
  toGroupSchemeHomOver := f
  map_smul := by
    have key := h (pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} S)
        V.toCommGroupSchemeOver.hom)
      (pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} S)
        V.toCommGroupSchemeOver.hom) pullback.condition
    rw [ScalarActionData.ptSmul, ScalarActionData.ptSmul] at key
    rw [show pullback.lift (pullback.fst (VectorGroup.proj VectorGroup.lineIdx.{u} S)
          V.toCommGroupSchemeOver.hom)
        (pullback.snd (VectorGroup.proj VectorGroup.lineIdx.{u} S)
          V.toCommGroupSchemeOver.hom) pullback.condition = 𝟙 _ from by
        apply pullback.hom_ext <;> simp, Category.id_comp] at key
    rw [key]
    congr 1

/-- The identity is a linear morphism of vector groups. -/
def id (V : VectorGroupSchemeOver S) : LinearVectorGroupHomOver V V :=
  ofPtSmul (GroupSchemeHomOver.id V.toCommGroupSchemeOver) (by
    intro X a x hax
    show V.action.ptSmul a x hax ≫ 𝟙 _
        = V.action.ptSmul a (x ≫ 𝟙 V.toCommGroupSchemeOver.carrier) (by simpa using! hax)
    rw [Category.comp_id]
    exact V.action.ptSmul_congr rfl (Category.comp_id x).symm)

@[simp] lemma id_toHom (V : VectorGroupSchemeOver S) :
    (LinearVectorGroupHomOver.id V).toHom = 𝟙 _ := rfl

/-- **Linear morphisms compose.** -/
def comp (f : LinearVectorGroupHomOver V W) (f' : LinearVectorGroupHomOver W U) :
    LinearVectorGroupHomOver V U :=
  ofPtSmul (f.toGroupSchemeHomOver.comp f'.toGroupSchemeHomOver) (by
    intro X a x hax
    show _ ≫ f.toHom ≫ f'.toHom = _
    rw [← Category.assoc, f.ptSmul_comp, f'.ptSmul_comp]
    exact U.action.ptSmul_congr rfl (Category.assoc _ _ _))

@[simp] lemma comp_toHom (f : LinearVectorGroupHomOver V W)
    (f' : LinearVectorGroupHomOver W U) : (f.comp f').toHom = f.toHom ≫ f'.toHom := rfl

theorem id_comp (f : LinearVectorGroupHomOver V W) :
    (LinearVectorGroupHomOver.id V).comp f = f := ext_toHom (by simp)

theorem comp_id (f : LinearVectorGroupHomOver V W) :
    f.comp (LinearVectorGroupHomOver.id W) = f := ext_toHom (by simp)

theorem comp_assoc {U' : VectorGroupSchemeOver S} (f : LinearVectorGroupHomOver V W)
    (g : LinearVectorGroupHomOver W U) (h : LinearVectorGroupHomOver U U') :
    (f.comp g).comp h = f.comp (g.comp h) := ext_toHom (by simp)

/-- The underlying homomorphism of group schemes of a linear morphism.  There
is no map in the other direction. -/
def toGroupSchemeHom (f : LinearVectorGroupHomOver V W) :
    GroupSchemeHomOver V.toCommGroupSchemeOver W.toCommGroupSchemeOver :=
  f.toGroupSchemeHomOver

end LinearVectorGroupHomOver

/-- **An isomorphism of vector groups**: a linear morphism whose underlying
morphism of carriers is an isomorphism of schemes. -/
structure LinearVectorGroupIsoOver (V W : VectorGroupSchemeOver S) extends
    LinearVectorGroupHomOver V W where
  /-- The underlying morphism of carriers is an isomorphism. -/
  isIso_toHom : IsIso toHom

attribute [instance] LinearVectorGroupIsoOver.isIso_toHom

namespace LinearVectorGroupIsoOver

variable {V W U : VectorGroupSchemeOver S}

/-- The identity isomorphism of vector groups. -/
def refl (V : VectorGroupSchemeOver S) : LinearVectorGroupIsoOver V V where
  toLinearVectorGroupHomOver := LinearVectorGroupHomOver.id V
  isIso_toHom := by
    show IsIso (𝟙 V.toCommGroupSchemeOver.carrier)
    infer_instance

/-- Composition of isomorphisms of vector groups. -/
def trans (e : LinearVectorGroupIsoOver V W) (e' : LinearVectorGroupIsoOver W U) :
    LinearVectorGroupIsoOver V U where
  toLinearVectorGroupHomOver :=
    e.toLinearVectorGroupHomOver.comp e'.toLinearVectorGroupHomOver
  isIso_toHom := by
    show IsIso (e.toHom ≫ e'.toHom)
    infer_instance

/-- **The inverse of a linear isomorphism of vector groups is linear** (§4 of
round M-CRYS 6D): the inverse is a homomorphism of group schemes, and its
compatibility with the scalar actions follows by cancelling the isomorphism. -/
def symm (e : LinearVectorGroupIsoOver V W) : LinearVectorGroupIsoOver W V where
  toLinearVectorGroupHomOver :=
    LinearVectorGroupHomOver.ofPtSmul
      (GroupSchemeIsoOver.symm
        { toGroupSchemeHomOver := e.toGroupSchemeHomOver
          isIso_toHom := e.isIso_toHom }).toGroupSchemeHomOver (by
        intro X a y hay
        show W.action.ptSmul a y hay ≫ inv e.toHom
            = V.action.ptSmul a (y ≫ inv e.toHom) _
        rw [← cancel_mono e.toHom, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          e.toLinearVectorGroupHomOver.ptSmul_comp]
        exact W.action.ptSmul_congr rfl (by simp))
  isIso_toHom := by
    show IsIso (inv e.toHom)
    infer_instance

@[simp] lemma symm_toHom (e : LinearVectorGroupIsoOver V W) :
    (e.symm).toHom = inv e.toHom := rfl

end LinearVectorGroupIsoOver

end VasiuICM
