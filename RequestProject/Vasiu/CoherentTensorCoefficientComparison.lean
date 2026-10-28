import RequestProject.Vasiu.CoherentTensorCoefficientNaturality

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

theorem exists_coherentSquareTensorMap_coefficient_comparison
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
    ∃ E : ((B ⊗[R] S) ⊗[A ⊗[R] S] (C ⊗[R] S)) ≃ₐ[S] ((B ⊗[A] C) ⊗[R] S),
      (∀ b s, E ((b ⊗ₜ[R] s) ⊗ₜ[A ⊗[R] S] 1) = (b ⊗ₜ[A] (1 : C)) ⊗ₜ[R] s) ∧
      (∀ c s, E (1 ⊗ₜ[A ⊗[R] S] (c ⊗ₜ[R] s)) = ((1 : B) ⊗ₜ[A] c) ⊗ₜ[R] s) ∧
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
  obtain ⟨E, hleft, hright⟩ :=
    exists_relativeTensorCoefficientBaseChangeEquiv R S A B C
  exact ⟨E, hleft, hright,
    coherentSquareTensorMap_coefficient_naturality R S f g l r h E hleft hright⟩

end VasiuICM
#print axioms VasiuICM.exists_coherentSquareTensorMap_coefficient_comparison
