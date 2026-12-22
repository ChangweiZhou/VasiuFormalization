import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Relative affine points over arbitrary test schemes via the native global-sections/Spec adjunction. -/
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry
namespace VasiuICM

/-- The absolute adjunction with the opposite hom explicitly removed. -/
def affinePointRingEquiv (Y : Scheme.{u}) (A : CommRingCat.{u}) :
    (Y ⟶ Spec A) ≃ (A ⟶ Γ(Y, ⊤)) where
  toFun g := ((ΓSpec.adjunction.homEquiv Y (op A)).symm g).unop
  invFun q := (ΓSpec.adjunction.homEquiv Y (op A)) q.op
  left_inv g := by
    simpa only [Quiver.Hom.op_unop] using!
      (ΓSpec.adjunction.homEquiv Y (op A)).apply_symm_apply g
  right_inv q := by simp

theorem affinePointRingEquiv_apply (Y : Scheme.{u}) (A : CommRingCat.{u}) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Y A g = (Scheme.ΓSpecIso A).inv ≫ g.appTop := by
  have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv
    (((ΓSpec.adjunction.homEquiv Y (op A)).symm g).unop)
  simpa only [Quiver.Hom.op_unop, Equiv.apply_symm_apply] using! h.symm

/-- Pullback of global sections is the literal source naturality map. -/
theorem affinePointRingEquiv_precomp {Y Z : Scheme.{u}} (A : CommRingCat.{u})
    (v : Z ⟶ Y) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Z A (v ≫ g) = affinePointRingEquiv Y A g ≫ v.appTop := by
  rw [affinePointRingEquiv_apply, affinePointRingEquiv_apply,
    Scheme.Hom.comp_appTop, Category.assoc]

/-- Naturality in the affine target records the over-base equation. -/
theorem affinePointRingEquiv_postcomp (Y : Scheme.{u}) {R A : CommRingCat.{u}}
    (α : R ⟶ A) (g : Y ⟶ Spec A) :
    affinePointRingEquiv Y R (g ≫ Spec.map α) = α ≫ affinePointRingEquiv Y A g := by
  have h := ΓSpec.adjunction.homEquiv_naturality_right_symm g α.op
  exact congrArg Quiver.Hom.unop h

/-- Relative points are exactly compatible ring maps; no affine hypothesis on Y. -/
def relativeAffineRingEquiv (Y : Scheme.{u}) {R A : CommRingCat.{u}}
    (α : R ⟶ A) (t : Y ⟶ Spec R) :
    (Over.mk t ⟶ Over.mk (Spec.map α)) ≃
      {q : A ⟶ Γ(Y, ⊤) // α ≫ q = affinePointRingEquiv Y R t} where
  toFun g := ⟨affinePointRingEquiv Y A g.left, by
    rw [← affinePointRingEquiv_postcomp]
    exact congrArg (affinePointRingEquiv Y R) (Over.w g)⟩
  invFun q := Over.homMk ((affinePointRingEquiv Y A).symm q.val) (by
    change (affinePointRingEquiv Y A).symm q.val ≫ Spec.map α = t
    apply (affinePointRingEquiv Y R).injective
    rw [affinePointRingEquiv_postcomp, Equiv.apply_symm_apply]
    exact q.property)
  left_inv g := by
    apply Over.OverMorphism.ext
    exact (affinePointRingEquiv Y A).symm_apply_apply g.left
  right_inv q := by
    apply Subtype.ext
    exact (affinePointRingEquiv Y A).apply_symm_apply q.val

/-- The base algebra action is determined by the given structural map. -/
def relativeGammaAlgebra (R : Type u) [CommRing R] (Y : Scheme.{u})
    (t : Y ⟶ Spec (CommRingCat.of R)) : Algebra R Γ(Y, ⊤) :=
  (affinePointRingEquiv Y (CommRingCat.of R) t).hom.toAlgebra

/-- The native structural algebra map is the explicit global-sections pullback. -/
theorem relativeGammaAlgebra_map (R : Type u) [CommRing R] (Y : Scheme.{u})
    (t : Y ⟶ Spec (CommRingCat.of R)) :
    letI := relativeGammaAlgebra R Y t
    algebraMap R Γ(Y, ⊤) = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ t.appTop).hom := by
  change (affinePointRingEquiv Y (CommRingCat.of R) t).hom = _
  rw [affinePointRingEquiv_apply]

/-- Relative Spec points correspond to algebra maps for the actual structural action. -/
def relativeAffineAlgHomEquiv (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (Y : Scheme.{u}) (t : Y ⟶ Spec (CommRingCat.of R)) :
    letI := relativeGammaAlgebra R Y t
    (Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) ≃
      (A →ₐ[R] Γ(Y, ⊤)) := by
  letI := relativeGammaAlgebra R Y t
  refine (relativeAffineRingEquiv Y (CommRingCat.ofHom (algebraMap R A)) t).trans ?_
  exact
    { toFun := fun q =>
        { toRingHom := q.val.hom
          commutes' := fun r => congrArg (fun z => z.hom r) q.property }
      invFun := fun q => ⟨CommRingCat.ofHom q.toRingHom, by
        ext r
        exact q.commutes r⟩
      left_inv := fun q => by
        apply Subtype.ext
        rfl
      right_inv := fun q => by
        ext a
        rfl }

/-- Evaluation readback on every element of the affine coordinate algebra. -/
theorem relativeAffineAlgHomEquiv_apply (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A]
    (Y : Scheme.{u}) (t : Y ⟶ Spec (CommRingCat.of R))
    (g : Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) (a : A) :
    letI := relativeGammaAlgebra R Y t
    relativeAffineAlgHomEquiv R A Y t g a =
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop).hom a := by
  change (affinePointRingEquiv Y (CommRingCat.of A) g.left).hom a = _
  rw [affinePointRingEquiv_apply]
  rfl

/-- Naturality uses the actual global-sections map, without identifying distinct algebra instances. -/
theorem relativeAffineAlgHomEquiv_naturality (R A : Type u)
    [CommRing R] [CommRing A] [Algebra R A]
    (Y Z : Scheme.{u}) (t : Y ⟶ Spec (CommRingCat.of R))
    (t' : Z ⟶ Spec (CommRingCat.of R)) (v : Z ⟶ Y) (hv : v ≫ t = t')
    (g : Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    letI := relativeGammaAlgebra R Y t
    letI := relativeGammaAlgebra R Z t'
    (relativeAffineAlgHomEquiv R A Z t'
      ((Over.homMk v hv : Over.mk t' ⟶ Over.mk t) ≫ g)).toRingHom =
      v.appTop.hom.comp (relativeAffineAlgHomEquiv R A Y t g).toRingHom := by
  change (affinePointRingEquiv Z (CommRingCat.of A) (v ≫ g.left)).hom =
    v.appTop.hom.comp (affinePointRingEquiv Y (CommRingCat.of A) g.left).hom
  exact congrArg (fun q => q.hom) (affinePointRingEquiv_precomp (CommRingCat.of A) v g.left)

end VasiuICM
