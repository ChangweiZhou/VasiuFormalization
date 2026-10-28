import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Actual coefficient-extension pushout squares, expressed in CommRingCat to
avoid silently replacing induced algebra actions on tensor products. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

def tensorCoefficientRingMap (f : A →ₐ[R] B) :
    CommRingCat.of (A ⊗[R] S) ⟶ CommRingCat.of (B ⊗[R] S) :=
  CommRingCat.ofHom (Algebra.TensorProduct.map f (AlgHom.id R S)).toRingHom

def tensorCoefficientLeft (A : Type u) [CommRing A] [Algebra R A] :
    CommRingCat.of A ⟶ CommRingCat.of (A ⊗[R] S) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

theorem tensorCoefficientRingMap_naturality (f : A →ₐ[R] B) :
    CommRingCat.ofHom f.toRingHom ≫ tensorCoefficientLeft R S B =
      tensorCoefficientLeft R S A ≫ tensorCoefficientRingMap R S f := by
  ext a
  rfl

theorem tensorCoefficientRingMap_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    tensorCoefficientRingMap R S (g.comp f) =
      tensorCoefficientRingMap R S f ≫ tensorCoefficientRingMap R S g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a s => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

/-- The actual square A→B, A⊗R S→B⊗R S is a pushout, not a premise. -/
theorem tensorCoefficientRingMap_isPushout (f : A →ₐ[R] B) :
    IsPushout (CommRingCat.ofHom f.toRingHom) (tensorCoefficientLeft R S A)
      (tensorCoefficientLeft R S B) (tensorCoefficientRingMap R S f) := by
  let iA : CommRingCat.of S ⟶ CommRingCat.of (A ⊗[R] S) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let iB : CommRingCat.of S ⟶ CommRingCat.of (B ⊗[R] S) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have hf : CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom f.toRingHom =
      CommRingCat.ofHom (algebraMap R B) := by
    ext r
    exact f.commutes r
  have hi : iA ≫ tensorCoefficientRingMap R S f = iB := by
    ext s
    change f 1 ⊗ₜ[R] s = (1 : B) ⊗ₜ[R] s
    rw [map_one]
  have hbig : IsPushout
      (CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom (algebraMap R S)) (tensorCoefficientLeft R S B)
      (iA ≫ tensorCoefficientRingMap R S f) := by
    rw [hf,hi]
    exact CommRingCat.isPushout_tensorProduct R B S
  exact hbig.of_left (tensorCoefficientRingMap_naturality R S f)
    (CommRingCat.isPushout_tensorProduct R A S)

end VasiuICM
#print axioms VasiuICM.tensorCoefficientRingMap_isPushout
