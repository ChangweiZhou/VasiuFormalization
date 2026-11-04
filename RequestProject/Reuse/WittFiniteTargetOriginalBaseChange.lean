import RequestProject.Reuse.WittFiniteTargetStepMap
import RequestProject.Reuse.NormalCoordinateOriginalBaseChange

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "C" => ((l → A) × (t → A))
variable (e : ((l → wittFiniteTargetRestrictedSubring p k n hn) ×
  (t → wittFiniteTargetRestrictedSubring p k n hn)) ≃ₗ[wittFiniteTargetRestrictedSubring p k n hn] P)

/-- Literal ambient scalar extension along the actual finite-target step. -/
def wittFiniteTargetOriginalBaseChange :
    let r := wittFiniteTargetStepMap p k n hn
    letI := ringHomTensorAddCommGroup A B r C
    letI := ringHomTensorTargetModule A B r C
    ringHomTensorCarrier A B r C ≃ₗ[B] P :=
  normalCoordinateOriginalBaseChange A B (wittFiniteTargetStepMap p k n hn) l t P e

theorem wittFiniteTargetOriginalBaseChange_tmul (b : B) (v : C) :
    wittFiniteTargetOriginalBaseChange p k n hn l t P e
      (ringHomTensorTmul A B (wittFiniteTargetStepMap p k n hn) C b v) =
      b • normalCoordinateOriginalReduction A B (wittFiniteTargetStepMap p k n hn) l t P e v :=
  normalCoordinateOriginalBaseChange_tmul A B (wittFiniteTargetStepMap p k n hn) l t P e b v
end VasiuICM
