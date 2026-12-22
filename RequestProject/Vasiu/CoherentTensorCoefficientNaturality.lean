import RequestProject.Vasiu.RightCoefficientTensorAlgHom
import RequestProject.Vasiu.CoherentSquareTensorMap
import RequestProject.Vasiu.RelativeTensorCoefficientBaseChange

/-! The canonical tensor map commutes with actual coefficient extension,
identified through BOTH legs of the actual relative-tensor comparison. -/
noncomputable section
universe u
open TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

theorem coherentSquareTensorMap_coefficient_naturality
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (h : l.comp f = r.comp g) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    letI := (tensorRightCoefficientAlgHom R S f).toRingHom.toAlgebra
    letI := (tensorRightCoefficientAlgHom R S g).toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S f)
    letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S g)
    ∀ E : ((B ⊗[R] S) ⊗[A ⊗[R] S] (C ⊗[R] S)) ≃ₐ[S] ((B ⊗[A] C) ⊗[R] S),
      (∀ b s, E ((b ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1) = (b ⊗ₜ[A] (1 : C)) ⊗ₜ[R] s) →
      (∀ c s, E (1 ⊗ₜ[A ⊗[R] S] (c ⊗ₜ[R] s)) = ((1 : B) ⊗ₜ[A] c) ⊗ₜ[R] s) →
      (tensorRightCoefficientAlgHom R S (coherentSquareTensorMap f g l r h)).comp E.toAlgHom =
        coherentSquareTensorMap
          (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
          (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
          (tensorRightCoefficientAlgHom_square R S f g l r h) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  letI := (tensorRightCoefficientAlgHom R S f).toRingHom.toAlgebra
  letI := (tensorRightCoefficientAlgHom R S g).toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S f)
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S g)
  intro E hleft hright
  apply AlgHom.coe_ringHom_injective
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b s =>
      change tensorRightCoefficientAlgHom R S (coherentSquareTensorMap f g l r h)
        (E ((b ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1)) =
        coherentSquareTensorMap
          (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
          (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
          (tensorRightCoefficientAlgHom_square R S f g l r h) ((b ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1)
      simp only [hleft,tensorRightCoefficientAlgHom_tmul,coherentSquareTensorMap_tmul,
        map_one,mul_one]
    | add x y hx hy => simpa only [map_add] using! congrArg₂ (· + ·) hx hy
  · apply RingHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c s =>
      change tensorRightCoefficientAlgHom R S (coherentSquareTensorMap f g l r h)
        (E (1 ⊗ₜ[A ⊗[R] S] (c ⊗ₜ[R] s))) =
        coherentSquareTensorMap
          (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
          (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
          (tensorRightCoefficientAlgHom_square R S f g l r h) (1 ⊗ₜ[A ⊗[R] S] (c ⊗ₜ[R] s))
      simp only [hright,tensorRightCoefficientAlgHom_tmul,coherentSquareTensorMap_tmul,
        map_one,one_mul]
    | add x y hx hy => simpa only [map_add] using! congrArg₂ (· + ·) hx hy

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_coefficient_naturality
