import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.IsTensorProduct
import RequestProject.Vasiu.IdealQuotientBaseChangeScalars

/-! The actual quotient square C→S, C/I→S/IS is a native algebra pushout. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (C S : Type u) [CommRing C] [CommRing S] [Algebra C S]
variable (I : Ideal C)

local instance idealReducedPushoutBaseAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem idealReducedBase_isPushout :
    Algebra.IsPushout C S (C ⧸ I) (S ⧸ I.map (algebraMap C S)) := by
  apply Algebra.IsPushout.of_equiv
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm
  apply RingHom.ext
  intro x
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x
  change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).symm
      (1 ⊗ₜ[C] (Ideal.Quotient.mk I c)) =
    Ideal.Quotient.mk (I.map (algebraMap C S)) (algebraMap C S c)
  rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul]
  simp [Algebra.smul_def]

theorem extendedIdeal_squareZero (hI : I ^ 2 = ⊥) :
    (I.map (algebraMap C S)) ^ 2 = ⊥ := by
  rw [← Ideal.map_pow,hI,Ideal.map_bot]

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.idealReducedBase_isPushout
#print axioms VasiuICM.EtaleDeformation.extendedIdeal_squareZero
