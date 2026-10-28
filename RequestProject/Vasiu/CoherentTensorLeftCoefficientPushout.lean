import RequestProject.Vasiu.CoherentTensorCoefficientBijective
import RequestProject.Vasiu.CoherentSquareTensorMapBijective
import RequestProject.Vasiu.CanonicalAwayBaseChangeBijectivity

/-! A genuine coefficient pushout certifies bijectivity of the LEFT scalar
extension of the SAME canonical tensor map, ready for eventual-map descent. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

theorem coherentSquareTensorMap_leftCoefficient_bijective_of_isPushout
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (h : l.comp f = r.comp g)
    (hp : IsPushout
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S f).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S g).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S l).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S r).toRingHom)) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S)
      (coherentSquareTensorMap f g l r h)) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  apply (tensorMap_left_bijective_iff_right (S := S)
    (coherentSquareTensorMap f g l r h)).mpr
  exact coherentSquareTensorMap_coefficient_bijective R S f g l r h
    (coherentSquareTensorMap_bijective_of_isPushout
      (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
      (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
      (tensorRightCoefficientAlgHom_square R S f g l r h) hp)

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_leftCoefficient_bijective_of_isPushout
