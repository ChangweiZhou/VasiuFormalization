import RequestProject.Vasiu.AmitsurCoefficientDifferentials

/-! The degree-one Amitsur complex becomes split exact after scalar extension
by S, via multiplication of the first two factors. No flatness is used here. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FaithfullyFlatAmitsurCoefficients
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable (M : Type u) [AddCommGroup M] [Module R M]

theorem degreeOne_contracting_homotopy
    (x : S ⊗[R] (S ⊗[R] (S ⊗[R] M))) :
    multiplyFront R S (S ⊗[R] (S ⊗[R] M))
        (LinearMap.lTensor S (differentialOne R S M) x) +
      LinearMap.lTensor S (differentialZero R S M)
        (multiplyFront R S (S ⊗[R] M) x) = x := by
  have h :
      (multiplyFront R S (S ⊗[R] (S ⊗[R] M))).comp
          (LinearMap.lTensor S (differentialOne R S M)) +
        (LinearMap.lTensor S (differentialZero R S M)).comp
          (multiplyFront R S (S ⊗[R] M)) = LinearMap.id := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro a
    apply TensorProduct.ext
    apply LinearMap.ext
    intro b
    apply TensorProduct.ext'
    intro c m
    change multiplyFront R S (S ⊗[R] (S ⊗[R] M))
        (LinearMap.lTensor S (differentialOne R S M)
          (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] m)))) +
      LinearMap.lTensor S (differentialZero R S M)
        (multiplyFront R S (S ⊗[R] M)
          (a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] m)))) =
        a ⊗ₜ[R] (b ⊗ₜ[R] (c ⊗ₜ[R] m))
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
      LinearMap.lTensor_tmul,differentialOne_tmul,
      TensorProduct.tmul_add,TensorProduct.tmul_sub,map_add,map_sub,
      multiplyFront_tmul,mul_one,one_mul,differentialZero_tmul]
    abel
  exact congrArg (fun f => f x) h

theorem exact_degreeOne_after_tensor :
    Function.Exact (LinearMap.lTensor S (differentialZero R S M))
      (LinearMap.lTensor S (differentialOne R S M)) := by
  intro x
  constructor
  · intro hx
    refine ⟨multiplyFront R S (S ⊗[R] M) x,?_⟩
    have h := degreeOne_contracting_homotopy R S M x
    rw [hx,map_zero,zero_add] at h
    exact h
  · rintro ⟨y,rfl⟩
    rw [← LinearMap.comp_apply,← LinearMap.lTensor_comp,
      differentialOne_comp_differentialZero]
    simp

end VasiuICM.FaithfullyFlatAmitsurCoefficients
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.degreeOne_contracting_homotopy
#print axioms VasiuICM.FaithfullyFlatAmitsurCoefficients.exact_degreeOne_after_tensor
