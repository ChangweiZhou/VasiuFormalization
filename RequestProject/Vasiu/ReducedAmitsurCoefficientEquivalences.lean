import RequestProject.Vasiu.IdealQuotientBaseChangePushout

/-! Actual quotient-cover coefficient identifications in the three degrees
needed for the square-zero lifting correction. No cocycle or lift is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C) (M : Type u) [AddCommGroup M]
variable [Module C M] [Module (C ⧸ I) M] [IsScalarTower C (C ⧸ I) M]

local instance reducedAmitsurBaseAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I
local instance reducedAmitsurPushout :
    Algebra.IsPushout C S (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBase_isPushout C S I

def reducedAmitsurZeroEquiv :
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M ≃ₗ[C] S ⊗[C] M :=
  (Algebra.IsPushout.cancelBaseChange C S (C ⧸ I)
    (S ⧸ I.map (algebraMap C S)) M).restrictScalars C

def reducedAmitsurOneEquiv :
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M) ≃ₗ[C] S ⊗[C] (S ⊗[C] M) :=
  (reducedAmitsurZeroEquiv C S I
    ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M)).trans
      ((reducedAmitsurZeroEquiv C S I M).lTensor S)

def reducedAmitsurTwoEquiv :
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
        ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M)) ≃ₗ[C]
      S ⊗[C] (S ⊗[C] (S ⊗[C] M)) :=
  (reducedAmitsurZeroEquiv C S I
    ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] M))).trans
        ((reducedAmitsurOneEquiv C S I M).lTensor S)

@[simp] theorem reducedAmitsurZeroEquiv_tmul (s : S) (m : M) :
    reducedAmitsurZeroEquiv C S I M
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I] m) = s ⊗ₜ[C] m := by
  apply (reducedAmitsurZeroEquiv C S I M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (Algebra.IsPushout.cancelBaseChange_symm_tmul C S (C ⧸ I)
    (S ⧸ I.map (algebraMap C S)) M s m).symm

@[simp] theorem reducedAmitsurOneEquiv_tmul (s t : S) (m : M) :
    reducedAmitsurOneEquiv C S I M
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I]
        (Ideal.Quotient.mk (I.map (algebraMap C S)) t ⊗ₜ[C ⧸ I] m)) =
      s ⊗ₜ[C] (t ⊗ₜ[C] m) := by
  simp [reducedAmitsurOneEquiv, reducedAmitsurZeroEquiv_tmul]

@[simp] theorem reducedAmitsurTwoEquiv_tmul (s t v : S) (m : M) :
    reducedAmitsurTwoEquiv C S I M
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I]
        (Ideal.Quotient.mk (I.map (algebraMap C S)) t ⊗ₜ[C ⧸ I]
          (Ideal.Quotient.mk (I.map (algebraMap C S)) v ⊗ₜ[C ⧸ I] m))) =
      s ⊗ₜ[C] (t ⊗ₜ[C] (v ⊗ₜ[C] m)) := by
  simp [reducedAmitsurTwoEquiv, reducedAmitsurZeroEquiv_tmul]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedAmitsurOneEquiv_tmul
#print axioms VasiuICM.EtaleDeformation.reducedAmitsurTwoEquiv_tmul
