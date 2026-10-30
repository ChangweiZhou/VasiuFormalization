import RequestProject.Vasiu.IdealQuotientBaseChangePushout
import RequestProject.Vasiu.FlatIdealTensorIdentification
import RequestProject.Vasiu.SquareZeroIdealQuotientModule

/-! Actual reduced-cover coefficients: (S/IS)⊗[C/I]I ≃ IS, with the literal
quotient-lift multiplication readback. No cover or local-lift existence is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) [Module.Flat C S]

local instance reducedIdealTensorBaseAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I
local instance reducedIdealTensorPushout :
    Algebra.IsPushout C S (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBase_isPushout C S I

def reducedSquareZeroIdealTensorEquiv :
    letI := squareZeroIdealQuotientModule I hI
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I ≃ₗ[S] I.map (algebraMap C S) := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  exact (Algebra.IsPushout.cancelBaseChange C S (C ⧸ I)
    (S ⧸ I.map (algebraMap C S)) I).trans (flatIdealTensorEquiv C S I)

@[simp] theorem reducedSquareZeroIdealTensorEquiv_tmul (s : S) (i : I) :
    letI := squareZeroIdealQuotientModule I hI
    (reducedSquareZeroIdealTensorEquiv C S I hI
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I] i) : S) =
        s * algebraMap C S i := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  change (flatIdealTensorEquiv C S I
    ((Algebra.IsPushout.cancelBaseChange C S (C ⧸ I)
      (S ⧸ I.map (algebraMap C S)) I)
        (algebraMap S (S ⧸ I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I] i)) : S) = _
  rw [← Algebra.IsPushout.cancelBaseChange_symm_tmul C S (C ⧸ I)
      (S ⧸ I.map (algebraMap C S)) I s i,
    LinearEquiv.apply_symm_apply,flatIdealTensorEquiv_tmul]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedSquareZeroIdealTensorEquiv_tmul
