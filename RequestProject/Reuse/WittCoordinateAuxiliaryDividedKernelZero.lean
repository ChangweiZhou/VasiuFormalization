import RequestProject.Reuse.WittCoordinateAuxiliaryNormalRecovery
import RequestProject.Reuse.WittCoordinateAuxiliaryKernel
import RequestProject.Reuse.FrameKernelOperatorVanishing

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*)
local notation "A" => S ⧸ J^(n+1)
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "P" => ((l → A) × (t → A))
local notation "F1" => wittCoordinateAuxiliaryDivided p k n hn
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "K" => Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

theorem wittCoordinateAuxiliaryDivided_kernel_zero (a : ↥I) (ha : (a : A) ∈ K) :
    F1 a = 0 := by
  let z : K := ⟨a,ha⟩
  have he : submoduleSupAddition A A _ _ (0,z) = a := by
    apply Subtype.ext
    change (0:A) + a = a
    exact zero_add _
  rw [← he]
  exact wittCoordinateAuxiliaryDivided_right p k n hn z

end VasiuICM
