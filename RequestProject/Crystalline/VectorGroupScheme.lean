import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import RequestProject.Crystalline.GroupSchemeOver

/-!
# Actual vector group schemes: `𝔾ₐ` and `V(M)` for a finite free module

Informal source references.

* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I–IV: the universal vector extension `0 → V → E(G) → G → 0` of a
  Barsotti–Tate group is an extension by a **vector group**, i.e. by the group
  scheme `V(M) = Spec Sym(M)` attached to a finite locally free module `M`; the
  simplest case is the additive group `𝔾ₐ = V(O_S)`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal is the dual of the Lie
  algebra of the universal vector extension.  The class of vector groups is
  therefore load-bearing for the source-facing construction, and the earlier
  rounds of this project could only carry it as an *arbitrary* predicate
  `Vec : CommGroupSchemeOver S → Prop` (see
  `RequestProject/Crystalline/DieudonneCrystalBoundaries.lean`, §2, and
  `DIEUDONNE_CRYSTAL_IMPLEMENTATION_REPORT.md`, §6: "there is no construction of
  `𝔾ₐ` as an `AlgebraicGeometry.Scheme`-valued group object").

This file removes that gap: it constructs, for **every** base scheme `S` and
every index type `n`, an actual `VasiuICM.CommGroupSchemeOver S` whose carrier
is Mathlib's affine space `𝔸(n; S)` and whose group law is the actual addition
of the coordinate functions.  For `n = PUnit` this is the additive group
`𝔾ₐ`, and for `n` finite it is the vector group of the finite free module
`O_S^n`; over an affine base `S = Spec R` the carrier is `Spec R[n]`
(`AlgebraicGeometry.AffineSpace.SpecIso`).

## Main declarations

* `VasiuICM.VectorGroup.affineSpaceGroup n S` — the actual commutative group
  scheme `V(O_S^n) = 𝔸(n; S)` over `S`.
* `VasiuICM.VectorGroup.Ga S` — the additive group `𝔾ₐ` over `S`.
* `VasiuICM.VectorGroup.affineSpaceGroup_ptAdd_appTop_coord` — the functor of
  points: on `S`-morphisms `X ⟶ 𝔸(n; S)` the group law is the coordinatewise
  sum of the global sections, i.e. the `A`-points of `V(O_S^n)` are `A^n`.
* `VasiuICM.isMonHom_homMk` — a workable criterion for a morphism of group
  schemes given in fibre-product form to be a homomorphism of group objects.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace
open scoped MonObj

noncomputable section

namespace VasiuICM

/-! ### A criterion for being a homomorphism of group objects

`CommGroupSchemeOver` is presented through actual fibre products, while
Mathlib's `IsMonHom` is stated in the cartesian monoidal language of `Over S`.
The following lemma translates between the two, and is what lets the
constructions of this file feed the `VectorExtension` machinery of
`DieudonneCrystalBoundaries.lean`. -/

section MonHom

variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)

/-- A morphism of the carriers over `S`, as a morphism of the objects of
`Over S` underlying two group schemes. -/
def homMkOver {f : G.carrier ⟶ H.carrier} (hf : f ≫ H.hom = G.hom) :
    G.overObj ⟶ H.overObj := Over.homMk f hf

@[simp] lemma homMkOver_left {f : G.carrier ⟶ H.carrier} (hf : f ≫ H.hom = G.hom) :
    (homMkOver G H hf).left = f := rfl

/-- **Homomorphism criterion.**  A morphism `f` of carriers over `S` which
preserves the identity section and the multiplication (the latter expressed by
the actual map `f ×_S f` of fibre products) is a homomorphism of group objects
of `Over S`. -/
lemma isMonHom_homMk {f : G.carrier ⟶ H.carrier} (hf : f ≫ H.hom = G.hom)
    (h1 : G.one ≫ f = H.one)
    (h2 : G.mul ≫ f =
      pullback.map G.hom G.hom H.hom H.hom f f (𝟙 S) (by simp [hf]) (by simp [hf]) ≫ H.mul) :
    IsMonHom (homMkOver G H hf) where
  one_hom := by
    apply Over.OverMorphism.ext
    simpa using! h1
  mul_hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, Over.tensorHom_left]
    simpa using! h2

end MonHom

namespace VectorGroup

variable {n : Type u} {S : Scheme.{u}}

/-- The structure morphism `𝔸(n; S) ⟶ S`, abbreviated. -/
abbrev proj (n : Type u) (S : Scheme.{u}) : 𝔸(n; S) ⟶ S := 𝔸(n; S) ↘ S

/-- The addition of `𝔸(n; S)`: the morphism `𝔸(n; S) ×_S 𝔸(n; S) ⟶ 𝔸(n; S)`
whose coordinates are the sums of the coordinates of the two projections. -/
def add (n : Type u) (S : Scheme.{u}) : sqOver (proj n S) ⟶ 𝔸(n; S) :=
  homOfVector (pullback.fst (proj n S) (proj n S) ≫ proj n S)
    (fun i => (pullback.fst (proj n S) (proj n S)).appTop (coord S i)
            + (pullback.snd (proj n S) (proj n S)).appTop (coord S i))

/-- The zero section `S ⟶ 𝔸(n; S)`: all coordinates are `0`. -/
def zero (n : Type u) (S : Scheme.{u}) : S ⟶ 𝔸(n; S) := homOfVector (𝟙 S) (fun _ => 0)

/-- The negation of `𝔸(n; S)`: all coordinates are negated. -/
def neg (n : Type u) (S : Scheme.{u}) : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (proj n S) (fun i => -(coord S i))

@[reassoc (attr := simp)] lemma add_proj : add n S ≫ proj n S = pullback.fst (proj n S) (proj n S) ≫ proj n S := by
  simp [add]

@[reassoc (attr := simp)] lemma zero_proj : zero n S ≫ proj n S = 𝟙 S := by simp [zero]

@[reassoc (attr := simp)] lemma neg_proj : neg n S ≫ proj n S = proj n S := by simp [neg]

/-- The coordinates of a morphism composed with the addition are the sums of
the coordinates of its two components. -/
lemma appTop_comp_add {X : Scheme.{u}} (h : X ⟶ sqOver (proj n S)) (i : n) :
    (h ≫ add n S).appTop (coord S i)
      = (h ≫ pullback.fst (proj n S) (proj n S)).appTop (coord S i)
        + (h ≫ pullback.snd (proj n S) (proj n S)).appTop (coord S i) := by
  simp [add, Scheme.Hom.comp_app]

lemma add_one_mul : oneSectionLift (proj n S) (zero n S) zero_proj ≫ add n S = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, ← Category.assoc, oneSectionLift, pullback.lift_fst]
    simp [zero]
  · intro i
    rw [appTop_comp_add]
    simp [oneSectionLift, zero, Scheme.Hom.comp_app]

lemma add_mul_one : sectionOneLift (proj n S) (zero n S) zero_proj ≫ add n S = 𝟙 _ := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, ← Category.assoc, sectionOneLift, pullback.lift_fst]
  · intro i
    rw [appTop_comp_add]
    simp [sectionOneLift, zero, Scheme.Hom.comp_app]

lemma add_assoc : mulFirstTwo (proj n S) (add n S) add_proj ≫ add n S
    = mulLastTwo (proj n S) (add n S) add_proj ≫ add n S := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, Category.assoc, add_proj, ← Category.assoc, ← Category.assoc,
      mulFirstTwo, mulLastTwo, pullback.lift_fst, pullback.lift_fst]
    simp
  · intro i
    rw [appTop_comp_add, appTop_comp_add, mulFirstTwo, mulLastTwo]
    simp only [pullback.lift_fst, pullback.lift_snd]
    rw [appTop_comp_add, appTop_comp_add]
    simp only [pullback.lift_fst, pullback.lift_snd,
      Scheme.Hom.comp_app, CommRingCat.comp_apply]
    ring

lemma add_neg_left : invLeftLift (proj n S) (neg n S) neg_proj ≫ add n S
    = proj n S ≫ zero n S := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, ← Category.assoc, invLeftLift, pullback.lift_fst,
      Category.assoc, zero_proj, neg_proj, Category.comp_id]
  · intro i
    rw [appTop_comp_add]
    simp [invLeftLift, neg, zero, Scheme.Hom.comp_app]

lemma add_neg_right : invRightLift (proj n S) (neg n S) neg_proj ≫ add n S
    = proj n S ≫ zero n S := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, ← Category.assoc, invRightLift, pullback.lift_fst,
      Category.assoc, zero_proj, Category.comp_id, Category.id_comp]
  · intro i
    rw [appTop_comp_add]
    simp [invRightLift, neg, zero, Scheme.Hom.comp_app]

lemma add_comm' : (pullbackSymmetry (proj n S) (proj n S)).hom ≫ add n S = add n S := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, add_proj, ← Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact pullback.condition.symm
  · intro i
    rw [appTop_comp_add, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
      add, homOfVector_appTop_coord]
    exact _root_.add_comm _ _

/-- **The vector group `V(O_S^n) = 𝔸(n; S)`.**

An actual commutative group scheme over an arbitrary base scheme `S`, with
carrier Mathlib's affine space `𝔸(n; S)` and with the actual additive group
law on coordinates.  For `n` finite this is the vector group attached to the
finite free module `O_S^n`; over `S = Spec R` its carrier is `Spec R[n]`.

This is the object Messing's universal vector extension is an extension by
(LNM 264, Ch. IV), and hence the object required by Vasiu §5.2.2. -/
def affineSpaceGroup (n : Type u) (S : Scheme.{u}) : CommGroupSchemeOver S where
  carrier := 𝔸(n; S)
  hom := proj n S
  mul := add n S
  one := zero n S
  inv := neg n S
  mul_hom := add_proj
  one_hom := zero_proj
  inv_hom := neg_proj
  one_mul := add_one_mul
  mul_one := add_mul_one
  mul_assoc := add_assoc
  inv_mul_cancel := add_neg_left
  mul_inv_cancel := add_neg_right
  mul_comm := add_comm'

@[simp] lemma affineSpaceGroup_carrier : (affineSpaceGroup n S).carrier = 𝔸(n; S) := rfl
@[simp] lemma affineSpaceGroup_hom : (affineSpaceGroup n S).hom = proj n S := rfl
@[simp] lemma affineSpaceGroup_mul : (affineSpaceGroup n S).mul = add n S := rfl
@[simp] lemma affineSpaceGroup_one : (affineSpaceGroup n S).one = zero n S := rfl
@[simp] lemma affineSpaceGroup_inv : (affineSpaceGroup n S).inv = neg n S := rfl

/-- **The additive group `𝔾ₐ` over an arbitrary base scheme.**

`𝔾ₐ = V(O_S) = 𝔸(1; S)`; over an affine base `S = Spec R` its carrier is
`Spec R[X]`.  This is the actual scheme-valued additive group object whose
absence was recorded as the blocking gap in
`DIEUDONNE_CRYSTAL_IMPLEMENTATION_REPORT.md`, §6. -/
def Ga (S : Scheme.{u}) : CommGroupSchemeOver S := affineSpaceGroup PUnit.{u + 1} S

@[simp] lemma Ga_carrier (S : Scheme.{u}) : (Ga S).carrier = 𝔸(PUnit.{u + 1}; S) := rfl

/-! ### The functor of points

The `X`-points of `V(O_S^n)` over `S` are the `n`-tuples of global sections of
`X`, with coordinatewise addition; this is the "`A`-points are `M ⊗_R A`"
description of the vector group in the free case `M = R^n`. -/

variable {X : Scheme.{u}}

/-- The sum of two `S`-morphisms `X ⟶ 𝔸(n; S)`, formed with the group law. -/
def ptAdd {f g : X ⟶ 𝔸(n; S)} (h : f ≫ proj n S = g ≫ proj n S) : X ⟶ 𝔸(n; S) :=
  pullback.lift f g h ≫ add n S

/-- **Functor of points of the vector group.**  The group law adds coordinates:
the `i`-th coordinate of the sum of two `S`-points is the sum of their `i`-th
coordinates. -/
@[simp] lemma affineSpaceGroup_ptAdd_appTop_coord {f g : X ⟶ 𝔸(n; S)}
    (h : f ≫ proj n S = g ≫ proj n S) (i : n) :
    (ptAdd h).appTop (coord S i) = f.appTop (coord S i) + g.appTop (coord S i) := by
  rw [ptAdd, appTop_comp_add, pullback.lift_fst, pullback.lift_snd]

/-- The sum of two `S`-points is again an `S`-point. -/
@[simp] lemma ptAdd_proj {f g : X ⟶ 𝔸(n; S)} (h : f ≫ proj n S = g ≫ proj n S) :
    ptAdd h ≫ proj n S = f ≫ proj n S := by
  rw [ptAdd, Category.assoc, add_proj, ← Category.assoc, pullback.lift_fst]

/-- The zero point is a neutral element for the group law on points. -/
lemma ptAdd_zero (f : X ⟶ 𝔸(n; S)) :
    ptAdd (f := f) (g := f ≫ proj n S ≫ zero n S) (by simp) = f := by
  refine hom_ext ?_ ?_
  · simp
  · intro i
    rw [affineSpaceGroup_ptAdd_appTop_coord]
    simp [zero, Scheme.Hom.comp_app]

end VectorGroup

end VasiuICM
