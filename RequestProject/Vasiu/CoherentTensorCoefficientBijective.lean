import RequestProject.Vasiu.CoherentTensorCoefficientComparison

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

theorem coherentSquareTensorMap_coefficient_bijective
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
    Function.Bijective (coherentSquareTensorMap
      (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
      (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
      (tensorRightCoefficientAlgHom_square R S f g l r h)) →
    Function.Bijective (tensorRightCoefficientAlgHom R S
      (coherentSquareTensorMap f g l r h)) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  letI := (tensorRightCoefficientAlgHom R S f).toRingHom.toAlgebra
  letI := (tensorRightCoefficientAlgHom R S g).toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S f)
  letI := IsScalarTower.of_algHom (tensorRightCoefficientAlgHom R S g)
  intro hb
  obtain ⟨E, _, _, hsquare⟩ :=
    exists_coherentSquareTensorMap_coefficient_comparison R S f g l r h
  have hs (z) :
      tensorRightCoefficientAlgHom R S (coherentSquareTensorMap f g l r h) (E z) =
        coherentSquareTensorMap
          (tensorRightCoefficientAlgHom R S f) (tensorRightCoefficientAlgHom R S g)
          (tensorRightCoefficientAlgHom R S l) (tensorRightCoefficientAlgHom R S r)
          (tensorRightCoefficientAlgHom_square R S f g l r h) z :=
    AlgHom.congr_fun hsquare z
  constructor
  · intro x y hxy
    apply E.symm.injective
    apply hb.1
    rw [← hs, ← hs, E.apply_symm_apply, E.apply_symm_apply]
    exact hxy
  · intro z
    obtain ⟨w, hw⟩ := hb.2 z
    exact ⟨E w, (hs w).trans hw⟩

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_coefficient_bijective
