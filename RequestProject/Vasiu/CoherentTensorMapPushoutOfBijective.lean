import RequestProject.Vasiu.CoherentSquareTensorMapBijective

/-! Converse for the SAME canonical tensor map: a bijection, not merely an
abstract ring equivalence, certifies its actual coherent square as a pushout. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
variable {R A B C T : Type u}
  [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]

theorem coherentSquareTensorMap_isPushout_of_bijective
    (f : A →ₐ[R] B) (g : A →ₐ[R] C) (l : B →ₐ[R] T) (r : C →ₐ[R] T)
    (h : l.comp f = r.comp g) :
    letI := f.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := IsScalarTower.of_algHom f
    letI := IsScalarTower.of_algHom g
    Function.Bijective (coherentSquareTensorMap f g l r h) →
      IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
        (CommRingCat.ofHom l.toRingHom) (CommRingCat.ofHom r.toRingHom) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  intro hb
  let e := (RingEquiv.ofBijective (coherentSquareTensorMap f g l r h).toRingHom hb).toCommRingCatIso
  apply (CommRingCat.isPushout_tensorProduct A B C).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) e
  · ext a
    rfl
  · ext a
    rfl
  · ext b
    change coherentSquareTensorMap f g l r h (b ⊗ₜ[A] (1 : C)) = l b
    rw [coherentSquareTensorMap_tmul,map_one,mul_one]
  · ext c
    change coherentSquareTensorMap f g l r h ((1 : B) ⊗ₜ[A] c) = r c
    rw [coherentSquareTensorMap_tmul,map_one,one_mul]

end VasiuICM
#print axioms VasiuICM.coherentSquareTensorMap_isPushout_of_bijective
