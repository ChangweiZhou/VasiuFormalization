import RequestProject.Vasiu.CoherentTensorLeftCoefficientPushout
import RequestProject.Vasiu.CoherentTensorMapPushoutOfBijective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Reflect the actual coherent-square tensor comparison under faithful scalar
extension. Neither Noetherianity nor a relative-dimension bound is needed. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable (D S : Type u) [CommRing D] [CommRing S] [Algebra D S]
  [Module.FaithfullyFlat D S]
variable {A B C T : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra D A] [Algebra D B] [Algebra D C] [Algebra D T]

/-- The supplied pushout is ONLY the literal scalar-extended square;
the stage square itself is proved from faithful flatness. -/
theorem coherentSquare_isPushout_of_faithful_coefficient
    (f : A →ₐ[D] B) (g : A →ₐ[D] C) (l : B →ₐ[D] T) (r : C →ₐ[D] T)
    (h : l.comp f = r.comp g)
    (hp : IsPushout
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D S f).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D S g).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D S l).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D S r).toRingHom)) :
    IsPushout (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
      (CommRingCat.ofHom l.toRingHom) (CommRingCat.ofHom r.toRingHom) := by
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom g
  let q := coherentSquareTensorMap f g l r h
  have hb := coherentSquareTensorMap_leftCoefficient_bijective_of_isPushout D S f g l r h hp
  have hb' : Function.Bijective (q.toLinearMap.lTensor S) := by
    change Function.Bijective (Algebra.TensorProduct.map (AlgHom.id S S) q) at hb
    convert hb using 1
    all_goals first | rfl | (funext x; induction x using TensorProduct.induction_on <;> simp_all)
  have hq : Function.Bijective q :=
    (Module.FaithfullyFlat.lTensor_bijective_iff_bijective D S q.toLinearMap).mp hb'
  exact coherentSquareTensorMap_isPushout_of_bijective f g l r h hq

end VasiuICM
#print axioms VasiuICM.coherentSquare_isPushout_of_faithful_coefficient
