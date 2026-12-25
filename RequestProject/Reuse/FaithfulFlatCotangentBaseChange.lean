import RequestProject.Reuse.FaithfulFlatConormalInjectivity
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! Actual tensor extension. The kernel premise is PROVED for the actual tensor extension.
The H1 conclusion uses the polynomial Generators.self presentation. -/
noncomputable section
namespace VasiuICM.FaithfulFlatSmoothDescent
open TensorProduct Algebra.Extension
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {D B : Type*} [CommRing D] [CommRing B] [Algebra D B]
variable (E : Type*) [CommRing E] [Algebra D E]

 def extensionBaseChangeHom (P : Algebra.Extension D B) :
    P.Hom (P.baseChange (T := E)) where
  toRingHom := algebraMap P.Ring (E ⊗[D] P.Ring)
  toRingHom_algebraMap x := by
    simp only [Algebra.TensorProduct.algebraMap_eq_includeRight]
    exact (Algebra.TensorProduct.includeRight (R := D) (A := E) (B := P.Ring)).commutes x
  algebraMap_toRingHom x := by
    change (Algebra.TensorProduct.map (AlgHom.id E E)
      (IsScalarTower.toAlgHom D P.Ring B)) (1 ⊗ₜ[D] x) = 1 ⊗ₜ[D] algebraMap P.Ring B x
    simp

 theorem extensionBaseChange_ker (P : Algebra.Extension D B) :
    (P.baseChange (T := E)).ker =
      P.ker.map (algebraMap P.Ring (E ⊗[D] P.Ring)) := by
  change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E E)
      (IsScalarTower.toAlgHom D P.Ring B)).toRingHom = _
  exact Algebra.TensorProduct.lTensor_ker (A := E)
    (IsScalarTower.toAlgHom D P.Ring B) P.algebraMap_surjective

 theorem extensionBaseChange_conormal_injective [Module.FaithfullyFlat D E]
    (P : Algebra.Extension D B) :
    Function.Injective (Cotangent.map (extensionBaseChangeHom E P)) := by
  letI faithfulFlatCotangentBaseChangeRingInstance : Module.FaithfullyFlat P.Ring (E ⊗[D] P.Ring) :=
    Module.FaithfullyFlat.of_linearEquiv P.Ring (P.Ring ⊗[D] E)
      (Algebra.TensorProduct.commRight D P.Ring E).symm.toLinearEquiv
  letI faithfulFlatCotangentRightAlgebra : Algebra P.Ring (P.baseChange (T := E)).Ring :=
    inferInstanceAs (Algebra P.Ring (E ⊗[D] P.Ring))
  letI faithfulFlatCotangentExtensionInstance : Module.FaithfullyFlat P.Ring (P.baseChange (T := E)).Ring :=
    faithfulFlatCotangentBaseChangeRingInstance
  exact conormalMap_injective P (P.baseChange (T := E))
    (extensionBaseChangeHom E P) rfl (extensionBaseChange_ker E P)

 theorem h1Cotangent_subsingleton_of_baseChange
    [Module.FaithfullyFlat D E] [Algebra.FormallySmooth E (E ⊗[D] B)] :
    Subsingleton (Algebra.H1Cotangent D B) := by
  let P := (Algebra.Generators.self D B).toExtension
  let Q := P.baseChange (T := E)
  letI faithfulFlatCotangentPolynomialSmoothInstance : Algebra.FormallySmooth D P.Ring :=
    inferInstanceAs (Algebra.FormallySmooth D (MvPolynomial B D))
  letI faithfulFlatCotangentTensorSmoothInstance : Algebra.FormallySmooth E Q.Ring :=
    inferInstanceAs (Algebra.FormallySmooth E (E ⊗[D] P.Ring))
  have hQ : Function.Injective Q.cotangentComplex :=
    (Q.cotangentComplex_injective_iff).mpr inferInstance
  have hf : Function.Injective (Cotangent.map (extensionBaseChangeHom E P)) :=
    extensionBaseChange_conormal_injective E P
  apply (P.cotangentComplex_injective_iff).mp
  intro x y hxy
  apply hf
  apply hQ
  rw [← CotangentSpace.map_cotangentComplex, ← CotangentSpace.map_cotangentComplex, hxy]

end VasiuICM.FaithfulFlatSmoothDescent
#print axioms VasiuICM.FaithfulFlatSmoothDescent.extensionBaseChange_ker
#print axioms VasiuICM.FaithfulFlatSmoothDescent.extensionBaseChange_conormal_injective
#print axioms VasiuICM.FaithfulFlatSmoothDescent.h1Cotangent_subsingleton_of_baseChange
