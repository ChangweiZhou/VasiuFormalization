import RequestProject.Vasiu.CoherentSquareTensorMap
import Mathlib.Algebra.Category.Ring.Constructions

/-! Bijectivity of the SAME canonical coherent-square tensor map, derived
from a genuine pushout square and both actual legs. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
variable {R A B C T : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

theorem coherentSquareTensorMap_bijective_of_isPushout
    (f : A →ₐ[R] B) (g : A →ₐ[R] C)
    (l : B →ₐ[R] T) (r : C →ₐ[R] T) (h : l.comp f = r.comp g)
    (hp : IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom l.toRingHom) (CommRingCat.ofHom r.toRingHom)) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (coherentSquareTensorMap f g l r h) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  let ht := CommRingCat.isPushout_tensorProduct A B C
  let e := (ht.isoIsPushout _ _ hp).commRingCatIsoToRingEquiv
  have hleft (b : B) : e (b ⊗ₜ[A] (1 : C)) = l b := by
    exact congrArg (fun k : CommRingCat.of B ⟶ CommRingCat.of T => k.hom b)
      (ht.inl_isoIsPushout_hom _ _ hp)
  have hright (c : C) : e ((1 : B) ⊗ₜ[A] c) = r c := by
    exact congrArg (fun k : CommRingCat.of C ⟶ CommRingCat.of T => k.hom c)
      (ht.inr_isoIsPushout_hom _ _ hp)
  have he : (coherentSquareTensorMap f g l r h).toRingHom = e.toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext b
      change coherentSquareTensorMap f g l r h (b ⊗ₜ[A] (1 : C)) = e (b ⊗ₜ[A] (1 : C))
      rw [coherentSquareTensorMap_tmul,map_one,mul_one,hleft]
    · ext c
      change coherentSquareTensorMap f g l r h ((1 : B) ⊗ₜ[A] c) = e ((1 : B) ⊗ₜ[A] c)
      rw [coherentSquareTensorMap_tmul,map_one,one_mul,hright]
  change Function.Bijective (coherentSquareTensorMap f g l r h).toRingHom
  rw [he]
  exact e.bijective

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_bijective_of_isPushout
