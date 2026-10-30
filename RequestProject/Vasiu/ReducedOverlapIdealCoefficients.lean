import RequestProject.Vasiu.ReducedAmitsurCoefficientEquivalences
import RequestProject.Vasiu.FlatIdealTensorIdentification
import RequestProject.Vasiu.SquareZeroIdealQuotientModule

/-! Literal overlap ideals are identified with the reduced Amitsur coefficients.
The maps use the actual extended ideal, not an abstract replacement module. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S] [Module.Flat C S]
variable (I : Ideal C) (hI : I ^ 2 = ⊥)
local instance overlapIdealReducedBase : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

def reducedOverlapIdealEquiv :
    letI := squareZeroIdealQuotientModule I hI
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I) ≃ₗ[C]
      I.map (algebraMap C (S ⊗[C] S)) := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  exact (reducedAmitsurOneEquiv C S I I).trans
    ((TensorProduct.assoc C S S I).symm.trans
      ((flatIdealTensorEquiv C (S ⊗[C] S) I).restrictScalars C))

@[simp] theorem reducedOverlapIdealEquiv_tmul (s t : S) (i : I) :
    letI := squareZeroIdealQuotientModule I hI
    (reducedOverlapIdealEquiv C S I hI
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I]
        (Ideal.Quotient.mk (I.map (algebraMap C S)) t ⊗ₜ[C ⧸ I] i)) : S ⊗[C] S) =
      (s ⊗ₜ[C] t) * algebraMap C (S ⊗[C] S) i := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  simp [reducedOverlapIdealEquiv, flatIdealTensorEquiv_tmul]

def reducedTripleOverlapIdealEquiv :
    letI := squareZeroIdealQuotientModule I hI
    (S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
      ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I]
        ((S ⧸ I.map (algebraMap C S)) ⊗[C ⧸ I] I)) ≃ₗ[C]
      I.map (algebraMap C (S ⊗[C] (S ⊗[C] S))) := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  exact (reducedAmitsurTwoEquiv C S I I).trans
    (((TensorProduct.assoc C S S I).symm.lTensor S).trans
      ((TensorProduct.assoc C S (S ⊗[C] S) I).symm.trans
        ((flatIdealTensorEquiv C (S ⊗[C] (S ⊗[C] S)) I).restrictScalars C)))

@[simp] theorem reducedTripleOverlapIdealEquiv_tmul (s t v : S) (i : I) :
    letI := squareZeroIdealQuotientModule I hI
    (reducedTripleOverlapIdealEquiv C S I hI
      (Ideal.Quotient.mk (I.map (algebraMap C S)) s ⊗ₜ[C ⧸ I]
        (Ideal.Quotient.mk (I.map (algebraMap C S)) t ⊗ₜ[C ⧸ I]
          (Ideal.Quotient.mk (I.map (algebraMap C S)) v ⊗ₜ[C ⧸ I] i))) :
      S ⊗[C] (S ⊗[C] S)) =
      (s ⊗ₜ[C] (t ⊗ₜ[C] v)) * algebraMap C (S ⊗[C] (S ⊗[C] S)) i := by
  letI := squareZeroIdealQuotientModule I hI
  letI : IsScalarTower C (C ⧸ I) I :=
    Module.IsTorsionBySet.isScalarTower (squareZeroIdealTorsion I hI)
  simp [reducedTripleOverlapIdealEquiv, flatIdealTensorEquiv_tmul]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.reducedOverlapIdealEquiv_tmul
#print axioms VasiuICM.EtaleDeformation.reducedTripleOverlapIdealEquiv_tmul
