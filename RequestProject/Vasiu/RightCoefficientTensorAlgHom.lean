import RequestProject.Vasiu.TensorCoefficientPushoutSquare

/-! Coefficient extension of an actual algebra map in the native right-S
orientation, retaining its genuine S-linear action. -/
noncomputable section
universe u
open TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

def tensorRightCoefficientAlgHom (f : A →ₐ[R] B) : A ⊗[R] S →ₐ[S] B ⊗[R] S :=
  { (tensorCoefficientRingMap R S f).hom with
    commutes' := fun s => by
      change f 1 ⊗ₜ[R] s = (1 : B) ⊗ₜ[R] s
      rw [map_one] }

@[simp]
theorem tensorRightCoefficientAlgHom_tmul (f : A →ₐ[R] B) (a : A) (s : S) :
    tensorRightCoefficientAlgHom R S f (a ⊗ₜ[R] s) = f a ⊗ₜ[R] s := rfl

theorem tensorRightCoefficientAlgHom_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    tensorRightCoefficientAlgHom R S (g.comp f) =
      (tensorRightCoefficientAlgHom R S g).comp (tensorRightCoefficientAlgHom R S f) := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a s => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

theorem tensorRightCoefficientAlgHom_square
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (h : l.comp f = r.comp g) :
    (tensorRightCoefficientAlgHom R S l).comp (tensorRightCoefficientAlgHom R S f) =
      (tensorRightCoefficientAlgHom R S r).comp (tensorRightCoefficientAlgHom R S g) := by
  rw [← tensorRightCoefficientAlgHom_comp, ← tensorRightCoefficientAlgHom_comp,h]

end VasiuICM
#print axioms VasiuICM.tensorRightCoefficientAlgHom_square
