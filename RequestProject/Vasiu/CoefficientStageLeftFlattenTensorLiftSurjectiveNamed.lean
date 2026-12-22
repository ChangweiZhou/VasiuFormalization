import RequestProject.Vasiu.CoefficientStageLeftFlattenNamedRings

/-! Surjectivity of the SAME two scalar-extended diagonal legs survives
canonical flattening, with no new maps or comparison premises. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
variable {R0 R B C V : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]
  [CommRing V] [Algebra R0 V]

theorem coefficientStageLeftNamedFlatten_tensorLift_surjective
    (E : Subalgebra R0 R) (T : Subalgebra E R)
    (l : E ⊗[R0] B →ₐ[E] E ⊗[R0] V)
    (r : E ⊗[R0] C →ₐ[E] E ⊗[R0] V)
    (h : Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageLeftNamedMap E T l)
      (coefficientStageLeftNamedMap E T r) (fun _ _ => Commute.all _ _))) :
    Function.Surjective (Algebra.TensorProduct.lift
      (coefficientStageFlatNamedMap E T l)
      (coefficientStageFlatNamedMap E T r)
      (fun _ _ => Commute.all _ _)) := by
  change Function.Surjective (Algebra.TensorProduct.lift
    (coefficientStageFlatNamedMap E T l) (coefficientStageFlatNamedMap E T r)
    (fun _ _ => Commute.all _ _))
  apply tensorLift_surjective_conjugation
    (coefficientStageFlatNamedMap E T l)
    (coefficientStageFlatNamedMap E T r)
    (coefficientStageLeftNamedMap E T l)
    (coefficientStageLeftNamedMap E T r)
    (coefficientStageLeftNamedFlattenEquiv E T B).symm
    (coefficientStageLeftNamedFlattenEquiv E T C).symm
    (coefficientStageLeftNamedFlattenEquiv E T V).symm _ _ h
  · intro x
    apply (coefficientStageLeftNamedFlattenEquiv E T V).injective
    simpa only [AlgEquiv.apply_symm_apply] using!
      (coefficientStageLeftNamedFlatten_naturality E T l
        ((coefficientStageLeftNamedFlattenEquiv E T B).symm x)).symm
  · intro x
    apply (coefficientStageLeftNamedFlattenEquiv E T V).injective
    simpa only [AlgEquiv.apply_symm_apply] using!
      (coefficientStageLeftNamedFlatten_naturality E T r
        ((coefficientStageLeftNamedFlattenEquiv E T C).symm x)).symm

end VasiuICM
#print axioms VasiuICM.coefficientStageLeftNamedFlatten_tensorLift_surjective
