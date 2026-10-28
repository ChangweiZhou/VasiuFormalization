import RequestProject.Vasiu.CoherentTensorCoefficientComparison
import RequestProject.Vasiu.CoherentTensorMapPushoutOfBijective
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

theorem coherentSquareTensorMap_coefficient_isPushout_of_left_bijective
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (h : l.comp f = r.comp g) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S)
      (coherentSquareTensorMap f g l r h)) →
    IsPushout
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S f).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S g).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S l).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom R S r).toRingHom) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  letI := (tensorRightCoefficientAlgHom R S f).toRingHom.toAlgebra
  letI := (tensorRightCoefficientAlgHom R S g).toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S f)
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S g)
  intro hb
  have hbR : Function.Bijective (tensorRightCoefficientAlgHom R S
      (coherentSquareTensorMap f g l r h)) :=
    (tensorMap_left_bijective_iff_right (S := S)
      (coherentSquareTensorMap f g l r h)).mp hb
  obtain ⟨E, _, _, hsquare⟩ :=
    exists_coherentSquareTensorMap_coefficient_comparison R S f g l r h
  apply coherentSquareTensorMap_isPushout_of_bijective
    (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
    (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
    (tensorRightCoefficientAlgHom_square R S f g l r h)
  rw [← hsquare]
  exact hbR.comp E.bijective

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_coefficient_isPushout_of_left_bijective
