import RequestProject.Reuse.CanonicalScalarExtensionAction
import RequestProject.Reuse.PowerSeriesFrobeniusCyclicAnnihilator

noncomputable section
namespace VasiuICM
open TensorProduct
variable (d p : ℕ) (k : Type*) [CommRing k] [ExpChar k p]
variable (M : Type*) [AddCommGroup M] [Module (MvPowerSeries (Fin d) k) M]
local notation "S" => MvPowerSeries (Fin d) k

/-- Literal tensor product with the Frobenius source action fixed explicitly. -/
def powerSeriesFrobeniusTensor : Type _ :=
  @TensorProduct S inferInstance S M inferInstance inferInstance
    (powerSeriesFrobeniusModule d p k) inferInstance

def powerSeriesFrobeniusTensorAddCommGroup : AddCommGroup (powerSeriesFrobeniusTensor d p k M) :=
  @TensorProduct.addCommGroup S inferInstance S M inferInstance inferInstance
    (powerSeriesFrobeniusModule d p k) inferInstance

def powerSeriesFrobeniusTensorTargetModule :
    letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
    Module S (powerSeriesFrobeniusTensor d p k M) :=
  letI := powerSeries_expChar d p k
  @scalarExtensionTargetModule S S inferInstance inferInstance (frobenius S p).toAlgebra
    M inferInstance inferInstance

def powerSeriesFrobeniusTmul (b : S) (m : M) : powerSeriesFrobeniusTensor d p k M :=
  @TensorProduct.tmul S inferInstance S M inferInstance inferInstance
    (powerSeriesFrobeniusModule d p k) inferInstance b m

theorem powerSeriesFrobeniusTensor_target_smul (b b' : S) (m : M) :
    @SMul.smul S (powerSeriesFrobeniusTensor d p k M)
      (powerSeriesFrobeniusTensorTargetModule d p k M).toSMul b
      (powerSeriesFrobeniusTmul d p k M b' m) =
    powerSeriesFrobeniusTmul d p k M (b * b') m := rfl

theorem powerSeriesFrobeniusTensor_balance (a b : S) (m : M) :
    powerSeriesFrobeniusTmul d p k M (a ^ p * b) m =
      powerSeriesFrobeniusTmul d p k M b (a • m) := by
  letI := powerSeries_expChar d p k
  exact @scalarExtensionTarget_balance S S inferInstance inferInstance
    (frobenius S p).toAlgebra M inferInstance inferInstance a b m

variable [PerfectRing k p]
theorem powerSeriesFrobeniusTensor_annihilator (hp : 0 < p) (c : M) :
    letI := powerSeries_expChar d p k
    letI := powerSeriesFrobeniusTensorAddCommGroup d p k M
    letI := powerSeriesFrobeniusTensorTargetModule d p k M
    Ideal.map (frobenius S p) (LinearMap.ker (LinearMap.toSpanSingleton S M c)) =
      LinearMap.ker (LinearMap.toSpanSingleton S (powerSeriesFrobeniusTensor d p k M)
        (powerSeriesFrobeniusTmul d p k M 1 c)) := by
  exact powerSeriesFrobenius_cyclicAnnihilator d p hp k M c
end VasiuICM
#print axioms VasiuICM.powerSeriesFrobeniusTensor
#print axioms VasiuICM.powerSeriesFrobeniusTensorTargetModule
#print axioms VasiuICM.powerSeriesFrobeniusTensor_target_smul
#print axioms VasiuICM.powerSeriesFrobeniusTensor_balance
#print axioms VasiuICM.powerSeriesFrobeniusTensor_annihilator
