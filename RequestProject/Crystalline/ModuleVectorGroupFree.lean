import RequestProject.Crystalline.ModuleVectorGroup
import RequestProject.Crystalline.VectorGroupPredicate
import RequestProject.Crystalline.LocallyFreeVectorExtensionClassification
import Mathlib.LinearAlgebra.Basis.Defs

set_option backward.isDefEq.respectTransparency false

/-!
# `V(M)` is a vector group when `M` is finite free

Informal source references.

* Mazur–Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, I §1: the vector group attached to a finite locally free
  module `M` is `V(M) = Spec Sym(M)`; for `M = O_S^n` it is the affine space
  `𝔸(n; S)` with its additive group law.
* W. Messing, LNM 264, I §1: the functor of points of `V(M)` is
  `Y ↦ Hom_{O_S}(M, O_Y(Y))`.

`RequestProject/Crystalline/ModuleVectorGroup.lean` constructs, for an arbitrary
`R`-module `M`, the actual commutative group scheme
`VasiuICM.moduleVectorGroup R M = Spec Sym_R(M)` over `Spec R` from its functor
of points.  This file proves that when `M` carries a **finite basis** the
resulting group scheme is an actual vector group in the intrinsic sense of
`VasiuICM.IsVectorGroup`, i.e. that it is isomorphic, as a group scheme over
`Spec R`, to the affine-space group `𝔸(n; Spec R) = V(O_S^n)`.

This is the module-to-vector-group constructor required by round M-CRYS 6G §5
in the finite free case: it produces an actual
`VasiuICM.LocallyFreeVectorGroup (Spec R)` out of a finite free module.

## Main declarations

* `VasiuICM.ModuleVectorGroup.freePt` — the point of `V(M)` with prescribed
  coordinates in a basis, with its naturality and additivity.
* `VasiuICM.ModuleVectorGroup.freePt_coords` — the functor of points of `V(M)`
  is coordinatewise: a point of `V(M)`, i.e. an element of
  `Hom_R(M, Γ(Y, O_Y))`, is recovered from its coordinates in a basis.
* `VasiuICM.ModuleVectorGroup.affineSpaceGroupIso` — the actual isomorphism of
  group schemes `𝔸(n; Spec R) ≅ V(M)` attached to a finite basis of `M`.
* `VasiuICM.isVectorGroup_moduleVectorGroup` — `V(M)` is a vector group.
* `VasiuICM.locallyFreeVectorGroupOfBasis` — the actual
  `LocallyFreeVectorGroup (Spec R)` attached to a finite free module.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AffineSpace MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace VasiuICM
namespace ModuleVectorGroup

variable {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M] [Module R M]
variable {n : Type u} [Fintype n]

/-! ## 1. Coordinates of points -/

/-- **The point of `V(M)` with prescribed coordinates.**  Given a basis `b` of
`M` and global sections `v i` of `Y`, the `R`-linear map `M → Γ(Y, O_Y)` sending
`b i` to `v i` (Messing LNM 264, I §1: the `Y`-points of `V(M)`). -/
def freePt (b : Module.Basis n R M) (Y : Over (Spec R)) (v : n → Γ(Y.left, ⊤)) :
    ↥(ptsSubgroup R M Y) := by
  refine ⟨{ toFun := fun m => ∑ i, gammaOver Y (b.repr m i) * v i
            map_zero' := by simp
            map_add' := ?_ }, ?_⟩
  · intro x y
    have h : ∀ i, gammaOver Y (b.repr (x + y) i)
        = gammaOver Y (b.repr x i) + gammaOver Y (b.repr y i) := by
      intro i
      rw [map_add, Finsupp.add_apply, map_add]
    simp only [h, add_mul]
    exact Finset.sum_add_distrib
  · intro r m
    show ∑ i, gammaOver Y (b.repr (r • m) i) * v i
      = gammaOver Y r * ∑ i, gammaOver Y (b.repr m i) * v i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc]

@[simp] theorem freePt_apply (b : Module.Basis n R M) (Y : Over (Spec R)) (v : n → Γ(Y.left, ⊤))
    (m : M) : (freePt b Y v).1 m = ∑ i, gammaOver Y (b.repr m i) * v i := rfl

/-- The coordinates of the point with prescribed coordinates are those
coordinates. -/
theorem freePt_basis (b : Module.Basis n R M) (Y : Over (Spec R)) (v : n → Γ(Y.left, ⊤))
    [DecidableEq n] (i : n) : (freePt b Y v).1 (b i) = v i := by
  rw [freePt_apply]
  rw [Finset.sum_eq_single i]
  · rw [b.repr_self, Finsupp.single_eq_same, map_one, one_mul]
  · intro j _ hj
    rw [b.repr_self, Finsupp.single_apply, if_neg hj, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- **A point of `V(M)` is determined by its coordinates** in a basis. -/
theorem freePt_coords (b : Module.Basis n R M) {Y : Over (Spec R)} (φ : ↥(ptsSubgroup R M Y)) :
    freePt b Y (fun i => φ.1 (b i)) = φ := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [freePt_apply]
  conv_rhs => rw [← b.sum_repr m]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (φ.2 (b.repr m i) (b i)).symm

/-- `freePt` is additive in the coordinates. -/
theorem freePt_add (b : Module.Basis n R M) (Y : Over (Spec R)) (v w : n → Γ(Y.left, ⊤)) :
    freePt b Y (v + w) = freePt b Y v + freePt b Y w := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  show ∑ i, gammaOver Y (b.repr m i) * (v i + w i)
    = (∑ i, gammaOver Y (b.repr m i) * v i) + ∑ i, gammaOver Y (b.repr m i) * w i
  simp only [mul_add]
  exact Finset.sum_add_distrib

/-- `freePt` is natural in the `Spec R`-scheme `Y`. -/
theorem ptsPullback_freePt (b : Module.Basis n R M) {Z Y : Over (Spec R)} (g : Z ⟶ Y)
    (v : n → Γ(Y.left, ⊤)) :
    ptsPullback g (freePt b Y v) = freePt b Z (fun i => g.left.appTop (v i)) := by
  refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
  rw [ptsPullback_apply, freePt_apply, freePt_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul, ← gammaOver_comp_apply]

/-! ## 2. The comparison morphism -/

variable (R n) in
/-- The affine-space group `𝔸(n; Spec R)`, as an object of `Over (Spec R)`. -/
abbrev affSpOver : Over (Spec R) := (VectorGroup.affineSpaceGroup n (Spec R)).overObj

/-- **The comparison morphism `𝔸(n; Spec R) ⟶ V(M)`** attached to a basis `b`:
the point of `V(M)` whose `i`-th coordinate is the `i`-th coordinate function of
affine space. -/
def basisHom (b : Module.Basis n R M) : affSpOver R n ⟶ vgOver R M :=
  ofPts (freePt b (affSpOver R n) fun i => coord (Spec R) i)

/-- The tautological point of `V(M)`: the identity morphism, read as a point. -/
abbrev tautPt : ↥(ptsSubgroup R M (vgOver R M)) := toPts (𝟙 (vgOver R M))

/-- **The comparison morphism `V(M) ⟶ 𝔸(n; Spec R)`** attached to a basis `b`:
its coordinates are the tautological coordinates of `V(M)`. -/
def basisInv (b : Module.Basis n R M) : vgOver R M ⟶ affSpOver R n :=
  Over.homMk (homOfVector (vgStruct R M) fun i => tautPt.1 (b i))
    (by simpa using! homOfVector_over (vgStruct R M) fun i => tautPt.1 (b i))

/-- The point of `V(M)` attached to the comparison morphism is the coordinate
point. -/
@[simp] theorem toPts_basisHom (b : Module.Basis n R M) :
    toPts (basisHom b) = freePt b (affSpOver R n) (fun i => coord (Spec R) i) :=
  toPts_ofPts _

/-- The coordinates of a morphism into `V(M)` composed with the comparison
morphism out of affine space. -/
theorem toPts_comp_basisHom (b : Module.Basis n R M) {Z : Over (Spec R)}
    (g : Z ⟶ affSpOver R n) :
    toPts (g ≫ basisHom b) = freePt b Z (fun i => g.left.appTop (coord (Spec R) i)) := by
  rw [toPts_comp, toPts_basisHom, ptsPullback_freePt]

theorem basisInv_comp_basisHom (b : Module.Basis n R M) : basisInv b ≫ basisHom b = 𝟙 _ := by
  apply (ptsEquiv (vgOver R M)).injective
  show toPts (basisInv b ≫ basisHom b) = toPts (𝟙 (vgOver R M))
  rw [toPts_comp_basisHom]
  have h : (fun i => (basisInv b).left.appTop (coord (Spec R) i))
      = fun i => (tautPt (R := R) (M := M)).1 (b i) := by
    funext i
    exact homOfVector_appTop_coord _ _ i
  rw [h]
  exact freePt_coords b tautPt

theorem basisHom_comp_basisInv (b : Module.Basis n R M) : basisHom b ≫ basisInv b = 𝟙 _ := by
  classical
  apply Over.OverMorphism.ext
  rw [Over.comp_left, Over.id_left]
  refine AffineSpace.hom_ext ?_ ?_
  · have h := Over.w (basisHom b ≫ basisInv b)
    rw [Over.comp_left] at h
    simpa using! h
  · intro i
    have hinv : (basisInv b).left.appTop (coord (Spec R) i) = (tautPt (R := R) (M := M)).1 (b i) :=
      homOfVector_appTop_coord _ _ i
    have h1 : ptsPullback (basisHom b) (tautPt (R := R) (M := M)) = toPts (basisHom b) := by
      rw [← toPts_comp, Category.comp_id]
    have h2 : (basisHom b).left.appTop ((tautPt (R := R) (M := M)).1 (b i))
        = coord (Spec R) i := by
      rw [← ptsPullback_apply, h1, toPts_basisHom, freePt_basis]
    rw [Scheme.Hom.comp_appTop]
    show (basisHom b).left.appTop ((basisInv b).left.appTop (coord (Spec R) i))
      = (𝟙 (𝔸(n; Spec R)) : 𝔸(n; Spec R) ⟶ 𝔸(n; Spec R)).appTop (coord (Spec R) i)
    rw [hinv, h2]
    simp

instance isMonHom_basisHom (b : Module.Basis n R M) : IsMonHom (basisHom b) where
  one_hom := by
    apply (ptsEquiv _).injective
    show toPts (η[affSpOver R n] ≫ basisHom b) = toPts η[vgOver R M]
    rw [toPts_comp_basisHom]
    have hone : η[vgOver R M] = (1 : 𝟙_ (Over (Spec R)) ⟶ vgOver R M) := by
      rw [_root_.CategoryTheory.Hom.one_def,
        toUnit_unique (toUnit (𝟙_ (Over (Spec R)))) (𝟙 _), Category.id_comp]
    rw [hone, toPts_one]
    have hzero : ∀ i, (η[affSpOver R n]).left.appTop (coord (Spec R) i) = 0 := by
      intro i
      exact homOfVector_appTop_coord _ _ i
    refine Subtype.ext (AddMonoidHom.ext fun m => ?_)
    rw [freePt_apply]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    rfl
  mul_hom := by
    apply (ptsEquiv _).injective
    show toPts (μ[affSpOver R n] ≫ basisHom b)
      = toPts ((basisHom b ⊗ₘ basisHom b) ≫ μ[vgOver R M])
    rw [toPts_comp_basisHom]
    have hmul : (basisHom b ⊗ₘ basisHom b) ≫ μ[vgOver R M]
        = (CartesianMonoidalCategory.fst _ _ ≫ basisHom b)
          * (CartesianMonoidalCategory.snd _ _ ≫ basisHom b) := by
      rw [_root_.CategoryTheory.Hom.mul_def, lift_fst_comp_snd_comp]
    rw [hmul, toPts_mul, toPts_comp_basisHom, toPts_comp_basisHom, ← freePt_add]
    congr 1
    funext i
    exact homOfVector_appTop_coord _ _ i

/-! ## 3. `V(M)` is a vector group -/

variable (R M) in
/-- **The isomorphism of group schemes `𝔸(n; Spec R) ≅ V(M)`** attached to a
finite basis of `M` (Mazur–Messing I §1: `V(O_S^n) = 𝔸(n; S)`). -/
def affineSpaceGroupIso (b : Module.Basis n R M) :
    GroupSchemeIsoOver (VectorGroup.affineSpaceGroup n (Spec R)) (moduleVectorGroup R M) where
  toGroupSchemeHomOver := GroupSchemeHomOver.ofOverHom (basisHom b)
  isIso_toHom := by
    have h1 := congrArg Over.Hom.left (basisHom_comp_basisInv b)
    have h2 := congrArg Over.Hom.left (basisInv_comp_basisHom b)
    rw [Over.comp_left, Over.id_left] at h1
    rw [Over.comp_left, Over.id_left] at h2
    exact ⟨⟨(basisInv b).left, h1, h2⟩⟩

end ModuleVectorGroup

/-- **`V(M)` is an actual vector group when `M` is finite free** (Mazur–Messing
I §1). -/
theorem isVectorGroup_moduleVectorGroup {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    [Module R M] {n : Type u} [Fintype n] (b : Module.Basis n R M) :
    IsVectorGroup (moduleVectorGroup R M) :=
  ⟨n, inferInstance, ⟨(ModuleVectorGroup.affineSpaceGroupIso R M b).symm⟩⟩

/-- **`V(M)` is an actual vector group for every finite free module**, with no
choice of basis in the statement (Mazur–Messing I §1). -/
theorem isVectorGroup_moduleVectorGroup_of_free {R : CommRingCat.{u}} {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    IsVectorGroup (moduleVectorGroup R M) :=
  isVectorGroup_moduleVectorGroup (Module.Free.chooseBasis R M)

/-- **The locally free vector group attached to a finite free module**: the
module-to-vector-group constructor of round M-CRYS 6G §5, in the finite free
case. -/
def locallyFreeVectorGroupOfBasis {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M]
    [Module R M] {n : Type u} [Fintype n] (b : Module.Basis n R M) :
    Va3.Dieudonne.Messing.LocallyFreeVectorGroup (Spec R) where
  toGroup := moduleVectorGroup R M
  isVectorGroupLocally := (isVectorGroup_moduleVectorGroup b).isVectorGroupLocally

/-- **The locally free vector group of a finite free module**, stated without a
choice of basis. -/
def locallyFreeVectorGroupOfFinFree (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] :
    Va3.Dieudonne.Messing.LocallyFreeVectorGroup (Spec R) where
  toGroup := moduleVectorGroup R M
  isVectorGroupLocally := isVectorGroup_moduleVectorGroup_of_free.isVectorGroupLocally

end VasiuICM

end
