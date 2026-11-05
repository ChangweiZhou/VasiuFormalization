import RequestProject.Reuse.TensorResidueTargetEquiv
noncomputable section
open TensorProduct
namespace VasiuICM
namespace TensorResidueTargetEquivOriginalConsumer
universe uR uA uB uV
variable (R : Type uR) (A : Type uA) (B : Type uB)
  [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [Algebra.IsEpi R A]
  (V : Type uV) [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

def tensorResidueTargetEquiv_originalType : (B ⊗[R] V) ≃ₗ[B] (B ⊗[A] V) := by
  exact VasiuICM.tensorResidueTargetEquiv R A B V

theorem tensorResidueTargetEquiv_tmul_originalType (b : B) (v : V) :
    tensorResidueTargetEquiv R A B V (b ⊗ₜ[R] v) = b ⊗ₜ[A] v := by
  exact VasiuICM.tensorResidueTargetEquiv_tmul R A B V b v

end TensorResidueTargetEquivOriginalConsumer
end VasiuICM
