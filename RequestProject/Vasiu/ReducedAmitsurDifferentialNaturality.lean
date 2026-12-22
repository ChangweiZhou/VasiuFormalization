import RequestProject.Vasiu.ReducedAmitsurCoefficientEquivalences
import RequestProject.Vasiu.AmitsurCoefficientDifferentials

/-! The actual reduced coefficient equivalences intertwine the signed Amitsur
maps. Thus the eventual lift-difference cocycle is transported with its signs intact. -/
noncomputable section
open TensorProduct
open VasiuICM.FaithfullyFlatAmitsurCoefficients
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C) (M : Type u) [AddCommGroup M]
variable [Module C M] [Module (C ⧸ I) M] [IsScalarTower C (C ⧸ I) M]

local instance reducedAmitsurNaturalityBaseAlgebra :
    Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := idealReducedBaseAlgebra C S I

theorem reducedAmitsur_differentialZero
    (x : (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M) :
    reducedAmitsurOneEquiv C S I M
      (differentialZero (C ⧸ I) (S ⧸ I.map (algebraMap C S)) M x) =
    differentialZero C S M (reducedAmitsurZeroEquiv C S I M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
    simp only [differentialZero_tmul, map_sub, reducedAmitsurZeroEquiv_tmul]
    simpa only [map_one] using! congrArg₂ (fun a b => a-b)
      (reducedAmitsurOneEquiv_tmul C S I M 1 s m)
      (reducedAmitsurOneEquiv_tmul C S I M s 1 m)

theorem reducedAmitsur_differentialOne
    (x : (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M)) :
    reducedAmitsurTwoEquiv C S I M
      (differentialOne (C ⧸ I) (S ⧸ I.map (algebraMap C S)) M x) =
    differentialOne C S M (reducedAmitsurOneEquiv C S I M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul t m =>
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective t
      simp only [differentialOne_tmul, map_add, map_sub, reducedAmitsurOneEquiv_tmul]
      have h1 := reducedAmitsurTwoEquiv_tmul C S I M 1 s t m
      have h2 := reducedAmitsurTwoEquiv_tmul C S I M s 1 t m
      have h3 := reducedAmitsurTwoEquiv_tmul C S I M s t 1 m
      simpa only [map_one] using! congrArg₂ (fun a b => a+b)
        (congrArg₂ (fun a b => a-b) h1 h2) h3

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedAmitsur_differentialZero
#print axioms VasiuICM.EtaleDeformation.reducedAmitsur_differentialOne
