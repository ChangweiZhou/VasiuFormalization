import RequestProject.Reuse.IdealNormalOperatorReduction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalRecovery
import RequestProject.Reuse.WittCoordinateAuxiliaryProjection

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

local notation "B" => S ⧸ J^n
local notation "IB" => Ideal.span {Ideal.Quotient.mk (J^n) E}
local notation "r" => wittCoordinateQuotientStep p k n
local notation "τ" => wittCoordinateQuotientFrobenius p k n
local notation "PB" => ((l → B) × (t → B))

theorem wittCoordinateAuxiliaryNormal_divided_reduction
    (U : P ≃ₗ[A] P) (V : PB ≃ₗ[B] PB)
    (hU : ∀ v, finiteCoordinateReduction A B r l t (U v) = V (finiteCoordinateReduction A B r l t v))
    (v : (l → A) × (t → ↥I)) :
    finiteCoordinateReduction A B r l t (idealNormalDivided A I σ F1 l t U v) =
      idealNormalDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t V
        (idealNormalCoordinateReduction A B r I IB l t (wittCoordinateAuxiliaryProjectionIdeal p k n) v) :=
  idealNormalDivided_reduction A B r I IB σ τ F1 ((wittCoordinateQuotientFrameData p k n).divided) l t (wittCoordinateAuxiliaryProjectionIdeal p k n)
    (fun a => wittCoordinateQuotientStep_frobenius p k n a)
    (fun a => (wittCoordinateAuxiliaryProjection_divided p k n hn a).symm) U V hU v

theorem wittCoordinateAuxiliaryNormal_frobenius_reduction
    (U : P ≃ₗ[A] P) (V : PB ≃ₗ[B] PB)
    (hU : ∀ v, finiteCoordinateReduction A B r l t (U v) = V (finiteCoordinateReduction A B r l t v))
    (v : P) :
    finiteCoordinateReduction A B r l t (idealNormalFrobenius A σ θ l t U v) =
      idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t V (finiteCoordinateReduction A B r l t v) := by
  apply idealNormalFrobenius_reduction A B r σ τ l t θ (τ (Ideal.Quotient.mk (J^n) E))
    (fun a => wittCoordinateQuotientStep_frobenius p k n a) _ U V hU v
  rw [wittCoordinateQuotientStep_frobenius,wittCoordinateQuotientStep_mk]

end VasiuICM
