import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import RequestProject.Crystalline.VectorGroupPredicate

/-!
# The vector group `V(M)` of an `O_S`-module, over an affine base

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §1: the extensions considered are
  extensions by a **vector group** `V(M) = Spec Sym(M)` attached to a (finite
  locally free) `O_S`-module `M`; the classifying functor is a functor on such
  modules.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1: the group scheme `V(M)` and its functor of points
  `V(M)(X) = Hom_{O_S}(M, O_X(X))`.
* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2.

## Why this file exists (round M-CRYS 6G, §5)

Until this round the project only had the finite **free** vector groups
`V(O_S^n) = 𝔸(n; S)` as actual objects
(`RequestProject/Crystalline/VectorGroupScheme.lean`), while the source-facing
class of kernels is the finite **locally free** one.  Round M-CRYS 6G requires
an actual module-to-vector-group constructor, built from actual algebraic
geometry — relative `Spec` of the symmetric algebra — rather than an opaque
carrier.

This file supplies it over an affine base `S = Spec R`:

* `VasiuICM.ModuleVectorGroup.vgOver R M` is the actual `Spec R`-scheme
  `Spec (Sym_R M)`;
* its functor of points is computed: `Hom_{Spec R}(Y, V(M))` is the group of
  `R`-linear maps `M → Γ(Y, O_Y)` (`vgRepresentableBy`), where "`R`-linear"
  means additive and semilinear along the structure map of `Y`
  (`ptsSubgroup`);
* consequently `V(M)` carries an actual commutative group-object structure
  (Mathlib's `CommGrpObj.ofRepresentableBy`), and
  `VasiuICM.moduleVectorGroup R M : CommGroupSchemeOver (Spec R)` is an actual
  commutative group scheme over `Spec R`, for an *arbitrary* `R`-module `M`;
* the group law is the actual addition of points
  (`moduleVectorGroup_pt_mul`).

No finiteness or projectivity of `M` is needed for the construction; those
hypotheses enter only when one asks for local triviality.

The construction is *relative* over the whole base `Spec R` — no fibrewise
constructions and no choice of points occur.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace VasiuICM
namespace ModuleVectorGroup

/-! ## 1. Morphisms into an affine scheme

The `Γ`–`Spec` adjunction, in the elementary form used throughout this file:
a morphism of schemes `X ⟶ Spec A` is the same thing as a ring homomorphism
`A ⟶ Γ(X, O_X)`. -/

/-- **Morphisms into `Spec A` are ring maps out of `A`** (the `Γ`–`Spec`
adjunction, in explicit form). -/
def specHomEquiv (X : Scheme.{u}) (A : CommRingCat.{u}) : (X ⟶ Spec A) ≃ (A ⟶ Γ(X, ⊤)) where
  toFun f := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  invFun φ := X.toSpecΓ ≫ Spec.map φ
  left_inv f := by
    show X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ f.appTop) = f
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    simp
  right_inv φ := by simp

/-- Compatibility of `specHomEquiv` with `Spec` of a ring map. -/
theorem specHomEquiv_comp_specMap {X : Scheme.{u}} {A B : CommRingCat.{u}} (g : X ⟶ Spec B)
    (ψ : A ⟶ B) : specHomEquiv X A (g ≫ Spec.map ψ) = ψ ≫ specHomEquiv X B g := by
  show (Scheme.ΓSpecIso A).inv ≫ (g ≫ Spec.map ψ).appTop = ψ ≫ (Scheme.ΓSpecIso B).inv ≫ g.appTop
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- Compatibility of `specHomEquiv` with precomposition by a morphism of
schemes. -/
theorem specHomEquiv_comp {X Y : Scheme.{u}} {A : CommRingCat.{u}} (g : X ⟶ Y) (f : Y ⟶ Spec A) :
    specHomEquiv X A (g ≫ f) = specHomEquiv Y A f ≫ g.appTop := by
  show (Scheme.ΓSpecIso A).inv ≫ (g ≫ f).appTop = ((Scheme.ΓSpecIso A).inv ≫ f.appTop) ≫ g.appTop
  rw [Scheme.Hom.comp_appTop, Category.assoc]

/-- The `R`-algebra structure of the global sections of a `Spec R`-scheme, as
an actual ring homomorphism. -/
def gammaOver {R : CommRingCat.{u}} (X : Over (Spec R)) : R ⟶ Γ(X.left, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ (X.hom : X.left ⟶ Spec R).appTop

theorem gammaOver_eq {R : CommRingCat.{u}} (X : Over (Spec R)) :
    gammaOver X = specHomEquiv X.left R X.hom := rfl

/-- The structure ring homomorphisms are compatible with morphisms of
`Spec R`-schemes. -/
theorem gammaOver_comp {R : CommRingCat.{u}} {X Y : Over (Spec R)} (g : Y ⟶ X) :
    gammaOver Y = gammaOver X ≫ g.left.appTop := by
  have hw : g.left ≫ X.hom = Y.hom := Over.w g
  rw [gammaOver, gammaOver, Category.assoc, ← Scheme.Hom.comp_appTop, hw]

theorem gammaOver_comp_apply {R : CommRingCat.{u}} {X Y : Over (Spec R)} (g : Y ⟶ X) (r : R) :
    gammaOver Y r = g.left.appTop (gammaOver X r) := by
  rw [gammaOver_comp g]; rfl

/-! ## 2. The functor of points of `V(M)`

Messing LNM 264, Ch. I §1: the `X`-points of `V(M)` are the `O_S`-linear maps
`M → O_X(X)`.  Over an affine base this is the group of additive maps
`M → Γ(X, O_X)` which are semilinear along the structure homomorphism. -/

variable (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]

/-- **The `Y`-points of `V(M)`**: the additive maps `M → Γ(Y, O_Y)` compatible
with the `R`-module structures, as an actual subgroup of the additive maps. -/
def ptsSubgroup (X : Over (Spec R)) : AddSubgroup (M →+ Γ(X.left, ⊤)) where
  carrier := {φ | ∀ (r : R) (m : M), φ (r • m) = gammaOver X r * φ m}
  zero_mem' := by intro r m; simp
  add_mem' := by
    intro a b ha hb r m
    simp only [AddMonoidHom.add_apply, ha r m, hb r m, mul_add]
  neg_mem' := by
    intro a ha r m
    simp only [AddMonoidHom.neg_apply, ha r m, mul_neg]

/-- The coordinate ring `Sym_R M` of the vector group, as an object of
`CommRingCat`. -/
abbrev symRing : CommRingCat.{u} := CommRingCat.of (SymmetricAlgebra R M)

/-- The structure morphism `V(M) = Spec Sym(M) ⟶ Spec R`. -/
def vgStruct : Spec (symRing R M) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))

/-- **The vector group `V(M) = Spec Sym_R(M)`**, as an actual object of the
category of `Spec R`-schemes (Mazur–Messing I §1, Messing LNM 264 I §1). -/
def vgOver : Over (Spec R) := Over.mk (vgStruct R M)

@[simp] theorem vgOver_left : (vgOver R M).left = Spec (symRing R M) := rfl
@[simp] theorem vgOver_hom : (vgOver R M).hom = vgStruct R M := rfl

variable {R M}

/-- The ring map attached to a `Spec R`-morphism into `V(M)` restricts to the
structure homomorphism on `R`. -/
theorem algebraMap_comp_specHomEquiv {Y : Over (Spec R)} (f : Y ⟶ vgOver R M) :
    CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫
      specHomEquiv Y.left (symRing R M) f.left = gammaOver Y := by
  rw [← specHomEquiv_comp_specMap]
  have hw : f.left ≫ vgStruct R M = Y.hom := Over.w f
  show specHomEquiv Y.left R (f.left ≫ vgStruct R M) = gammaOver Y
  rw [hw]; rfl

/-- **The point of `V(M)` attached to a `Spec R`-morphism**: restrict the
corresponding map of coordinate rings along `M ↪ Sym(M)`. -/
def toPts {Y : Over (Spec R)} (f : Y ⟶ vgOver R M) : ↥(ptsSubgroup R M Y) := by
  refine ⟨{ toFun := fun m => specHomEquiv Y.left (symRing R M) f.left (SymmetricAlgebra.ι R M m)
            map_zero' := by simp
            map_add' := by intro a b; simp }, ?_⟩
  intro r m
  have h2 := congrArg (fun (t : R ⟶ Γ(Y.left, ⊤)) => t r) (algebraMap_comp_specHomEquiv f)
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul, Algebra.smul_def]
  rw [map_mul]
  exact congrArg (fun z => z * _) h2

@[simp] theorem toPts_apply {Y : Over (Spec R)} (f : Y ⟶ vgOver R M) (m : M) :
    (toPts f).1 m = specHomEquiv Y.left (symRing R M) f.left (SymmetricAlgebra.ι R M m) := rfl

/-- A point of `V(M)`, read as a linear map for the algebra structure induced by
the structure morphism. -/
def ptsLinear {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) :
    letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
    M →ₗ[R] Γ(Y.left, ⊤) :=
  letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
  { toFun := φ.1
    map_add' := by intro a b; simp
    map_smul' := by
      intro r m
      have := φ.2 r m
      simpa [Algebra.smul_def] using! this }

/-- The ring homomorphism `Sym(M) → Γ(Y, O_Y)` attached to a point, by the
universal property of the symmetric algebra. -/
def ptsLift {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) : symRing R M ⟶ Γ(Y.left, ⊤) :=
  letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
  CommRingCat.ofHom (SymmetricAlgebra.lift (ptsLinear φ)).toRingHom

theorem algebraMap_comp_ptsLift {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) :
    CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ ptsLift φ = gammaOver Y := by
  letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
  ext r
  exact (SymmetricAlgebra.lift (ptsLinear φ)).commutes r

theorem ptsLift_ι {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) (m : M) :
    ptsLift φ (SymmetricAlgebra.ι R M m) = φ.1 m := by
  letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
  exact SymmetricAlgebra.lift_ι_apply (ptsLinear φ) m

/-- **The `Spec R`-morphism into `V(M)` attached to a point.** -/
def ofPts {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) : Y ⟶ vgOver R M :=
  Over.homMk ((specHomEquiv Y.left (symRing R M)).symm (ptsLift φ)) (by
    have h : specHomEquiv Y.left R
        ((specHomEquiv Y.left (symRing R M)).symm (ptsLift φ) ≫ vgStruct R M) = gammaOver Y := by
      rw [vgStruct, specHomEquiv_comp_specMap, Equiv.apply_symm_apply]
      exact algebraMap_comp_ptsLift φ
    exact (specHomEquiv Y.left R).injective h)

/-- Two ring maps out of `Sym(M)` which agree on `R` and on `M` agree. -/
theorem symRingHom_ext {Y : Over (Spec R)} {ψ χ : symRing R M ⟶ Γ(Y.left, ⊤)}
    (hψ : CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ ψ = gammaOver Y)
    (hχ : CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) ≫ χ = gammaOver Y)
    (h : ∀ m : M, ψ (SymmetricAlgebra.ι R M m) = χ (SymmetricAlgebra.ι R M m)) : ψ = χ := by
  letI : Algebra R Γ(Y.left, ⊤) := (gammaOver Y).hom.toAlgebra
  let Ψ : SymmetricAlgebra R M →ₐ[R] Γ(Y.left, ⊤) :=
    { ψ.hom with commutes' := fun r => congrArg (fun (t : R ⟶ Γ(Y.left, ⊤)) => t r) hψ }
  let X : SymmetricAlgebra R M →ₐ[R] Γ(Y.left, ⊤) :=
    { χ.hom with commutes' := fun r => congrArg (fun (t : R ⟶ Γ(Y.left, ⊤)) => t r) hχ }
  have hΨX : Ψ = X := SymmetricAlgebra.algHom_ext (LinearMap.ext h)
  exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom hΨX)

/-- **The functor of points of `V(M)`** (Messing LNM 264, I §1): `Spec R`-morphisms
`Y ⟶ V(M)` are exactly the `R`-linear maps `M → Γ(Y, O_Y)`. -/
def ptsEquiv (Y : Over (Spec R)) : (Y ⟶ vgOver R M) ≃ ↥(ptsSubgroup R M Y) where
  toFun := toPts
  invFun := ofPts
  left_inv f := by
    apply Over.OverMorphism.ext
    show (specHomEquiv Y.left (symRing R M)).symm (ptsLift (toPts f)) = f.left
    rw [← Equiv.symm_apply_apply (specHomEquiv Y.left (symRing R M)) f.left]
    congr 1
    refine symRingHom_ext (algebraMap_comp_ptsLift _) (algebraMap_comp_specHomEquiv f) ?_
    intro m
    rw [ptsLift_ι]
    rfl
  right_inv φ := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro m
    show specHomEquiv Y.left (symRing R M) (ofPts φ).left (SymmetricAlgebra.ι R M m) = φ.1 m
    rw [show (ofPts φ).left
        = (specHomEquiv Y.left (symRing R M)).symm (ptsLift φ) from rfl,
      Equiv.apply_symm_apply, ptsLift_ι]

/-! ## 3. The group structure

The points functor takes values in commutative groups, and it is represented by
`V(M)`; Mathlib's `CommGrpObj.ofRepresentableBy` then endows `V(M)` with an
actual commutative group-object structure in `Over (Spec R)`. -/

/-- Pulling points back along a morphism of `Spec R`-schemes. -/
def ptsPullback {Z W : Over (Spec R)} (g : Z ⟶ W) :
    ↥(ptsSubgroup R M W) →+ ↥(ptsSubgroup R M Z) where
  toFun φ := ⟨(g.left.appTop).hom.toAddMonoidHom.comp φ.1, by
    intro r m
    show g.left.appTop (φ.1 (r • m)) = _
    rw [φ.2 r m, map_mul, ← gammaOver_comp_apply]
    rfl⟩
  map_zero' := by apply Subtype.ext; apply AddMonoidHom.ext; intro m; simp
  map_add' a b := by apply Subtype.ext; apply AddMonoidHom.ext; intro m; simp

@[simp] theorem ptsPullback_apply {Z W : Over (Spec R)} (g : Z ⟶ W) (φ : ↥(ptsSubgroup R M W))
    (m : M) : (ptsPullback g φ).1 m = g.left.appTop (φ.1 m) := rfl

theorem ptsPullback_id (Z : Over (Spec R)) :
    ptsPullback (M := M) (𝟙 Z) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun φ => Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [ptsPullback_apply]
  show (𝟙 Z : Z ⟶ Z).left.appTop (φ.1 m) = φ.1 m
  simp

theorem ptsPullback_comp {Z Y W : Over (Spec R)} (a : Z ⟶ Y) (b : Y ⟶ W) :
    ptsPullback (M := M) (a ≫ b) = (ptsPullback a).comp (ptsPullback b) := by
  refine AddMonoidHom.ext fun φ => Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [ptsPullback_apply]
  show (a ≫ b).left.appTop (φ.1 m) = a.left.appTop (b.left.appTop (φ.1 m))
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

/-- The point of a composite is the pullback of the point. -/
theorem toPts_comp {Z Y : Over (Spec R)} (g : Z ⟶ Y) (f : Y ⟶ vgOver R M) :
    toPts (g ≫ f) = ptsPullback g (toPts f) := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [ptsPullback_apply, toPts_apply, toPts_apply, Over.comp_left, specHomEquiv_comp]
  rfl

set_option maxHeartbeats 1000000 in
variable (R M) in
/-- **The functor of points of `V(M)`, as a presheaf of commutative groups** on
the category of `Spec R`-schemes. -/
def ptsFunctor : (Over (Spec R))ᵒᵖ ⥤ CommGrpCat.{u} where
  obj X := CommGrpCat.of (Multiplicative ↥(ptsSubgroup R M X.unop))
  map {X Y} f := CommGrpCat.ofHom
    (AddMonoidHom.toMultiplicative (ptsPullback (M := M) f.unop))
  map_id X := by
    apply CommGrpCat.hom_ext
    show AddMonoidHom.toMultiplicative (ptsPullback (M := M) (𝟙 X.unop)) = _
    rw [ptsPullback_id]
    rfl
  map_comp {X Y Z} f g := by
    apply CommGrpCat.hom_ext
    show AddMonoidHom.toMultiplicative (ptsPullback (M := M) (g.unop ≫ f.unop)) = _
    rw [ptsPullback_comp]
    rfl

variable (R M) in
/-- **`V(M)` represents the functor of points** (Messing LNM 264, I §1). -/
def vgRepresentableBy :
    (ptsFunctor R M ⋙ forget CommGrpCat).RepresentableBy (vgOver R M) where
  homEquiv {Y} := ptsEquiv Y
  homEquiv_comp {Y Z} f g := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro m
    show specHomEquiv Y.left (symRing R M) (f ≫ g).left (SymmetricAlgebra.ι R M m)
      = f.left.appTop (specHomEquiv Z.left (symRing R M) g.left (SymmetricAlgebra.ι R M m))
    rw [Over.comp_left, specHomEquiv_comp]
    rfl

variable (R M) in
/-- **`V(M)` is a commutative group object of `Over (Spec R)`** — the actual
vector group of the module `M`. -/
instance vgCommGrpObj : CommGrpObj (vgOver R M) :=
  CommGrpObj.ofRepresentableBy _ (ptsFunctor R M) (vgRepresentableBy R M)

open scoped MonObj in
/-- **The group law of `V(M)` is the addition of points** (proved): under the
identification of `Spec R`-morphisms `Y ⟶ V(M)` with `R`-linear maps
`M → Γ(Y, O_Y)`, the group law of the vector group is the pointwise sum. -/
theorem toPts_mul {Y : Over (Spec R)} (f g : Y ⟶ vgOver R M) :
    toPts (f * g) = toPts f + toPts g :=
  ((yonedaMonObjIsoOfRepresentableBy (vgOver R M)
      (ptsFunctor R M ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat)
      (vgRepresentableBy R M)).hom.app (Opposite.op Y)).hom.map_mul f g

open scoped MonObj in
/-- **The neutral point of `V(M)` is the zero linear map** (proved). -/
theorem toPts_one {Y : Over (Spec R)} : toPts (1 : Y ⟶ vgOver R M) = 0 :=
  ((yonedaMonObjIsoOfRepresentableBy (vgOver R M)
      (ptsFunctor R M ⋙ forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat)
      (vgRepresentableBy R M)).hom.app (Opposite.op Y)).hom.map_one

/-- Points of `V(M)`: the equivalence sends `ofPts` back to the given point. -/
@[simp] theorem toPts_ofPts {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) :
    toPts (ofPts φ) = φ := (ptsEquiv Y).right_inv φ

end ModuleVectorGroup

open ModuleVectorGroup in
/-- **The vector group `V(M) = Spec Sym_R(M)` of an `R`-module `M`**, as an
actual commutative group scheme over `Spec R` (Mazur–Messing I §1; Messing
LNM 264, I §1).

The carrier is the actual relative spectrum of the actual symmetric algebra, the
structure morphism is `Spec` of the actual structural algebra map, and the group
law is the actual addition of points `Hom_R(M, Γ(Y, O_Y))`. -/
def moduleVectorGroup (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M] :
    CommGroupSchemeOver (Spec R) :=
  CommGroupSchemeOver.ofOverComm (ModuleVectorGroup.vgOver R M)

@[simp] theorem moduleVectorGroup_carrier (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    [Module R M] : (moduleVectorGroup R M).carrier = Spec (ModuleVectorGroup.symRing R M) := rfl

end VasiuICM
