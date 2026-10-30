import RequestProject.Vasiu.ReducedOverlapIdealCoefficients
import RequestProject.Vasiu.ReducedAmitsurDifferentialNaturality
import RequestProject.Vasiu.AmitsurCoefficientMapNaturality

/-! A literal right-minus-left ring difference is a cocycle in the actual
reduced ideal coefficients. The proof reflects d1*d0=0 through flat tensor
inclusions; it does not assume a derivation cocycle or projectivity. -/
noncomputable section
open TensorProduct
open VasiuICM.FaithfullyFlatAmitsurCoefficients
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥)
local instance overlapDifferenceReducedBase : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

def overlapCoefficientRightUnit : S ⊗[C] (S ⊗[C] C) ≃ₗ[C] S ⊗[C] S :=
  (TensorProduct.rid C S).lTensor S

theorem reducedOverlapIdeal_forget :
    letI := squareZeroIdealQuotientModule I hI
    ∀ x : (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I),
    overlapCoefficientRightUnit C S
      (((I.subtype.lTensor S).lTensor S) (reducedAmitsurOneEquiv C S I I x)) =
        (reducedOverlapIdealEquiv C S I hI x : S ⊗[C] S) := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,Submodule.coe_add,hx,hy]
  | tmul s x =>
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add,map_add,Submodule.coe_add,hx,hy]
    | tmul t i =>
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
      rw [reducedAmitsurOneEquiv_tmul,reducedOverlapIdealEquiv_tmul]
      change s ⊗ₜ[C] ((i : C) • t) = (s ⊗ₜ[C] t) * algebraMap C (S ⊗[C] S) i
      rw [TensorProduct.tmul_smul,Algebra.smul_def,mul_comm]

theorem reducedOverlap_cocycle_of_ring_difference :
    letI := squareZeroIdealQuotientModule I hI
    ∀ (x : (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I)) (a : S),
    (reducedOverlapIdealEquiv C S I hI x : S ⊗[C] S) =
      1 ⊗ₜ[C] a - a ⊗ₜ[C] 1 →
    differentialOne (C ⧸ I) (S ⧸ I.map (algebraMap C S)) I x = 0 := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  intro x a hx
  have hi : ((I.subtype.lTensor S).lTensor S) (reducedAmitsurOneEquiv C S I I x) =
      differentialZero C S C (a ⊗ₜ[C] (1 : C)) := by
    apply (overlapCoefficientRightUnit C S).injective
    rw [reducedOverlapIdeal_forget C S I hI,hx,differentialZero_tmul,map_sub]
    simp [overlapCoefficientRightUnit]
  have hz := differentialOne_eq_zero_of_injective_coefficients C S I.subtype
    I.injective_subtype (reducedAmitsurOneEquiv C S I I x) (a ⊗ₜ[C] (1 : C)) hi
  apply (reducedAmitsurTwoEquiv C S I I).injective
  rw [map_zero,reducedAmitsur_differentialOne]
  exact hz

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedOverlapIdeal_forget
#print axioms VasiuICM.EtaleDeformation.reducedOverlap_cocycle_of_ring_difference
