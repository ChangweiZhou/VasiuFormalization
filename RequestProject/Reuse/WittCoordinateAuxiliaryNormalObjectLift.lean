import RequestProject.Reuse.WittCoordinateNormalAutomorphismLift
import RequestProject.Reuse.WittCoordinateAuxiliarySubmoduleReduction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalKernel
import RequestProject.Reuse.FiniteCoordinateAutomorphismReduction

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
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

local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "QB" => LinearMap.range (idealNormalInclusion B IB l t)

theorem wittCoordinateAuxiliaryNormal_object_exists_lift (V : PB ≃ₗ[B] PB) :
    ∃ U : P ≃ₗ[A] P,
      (∀ v : P, finiteCoordinateReduction A B r l t (U v) = V (finiteCoordinateReduction A B r l t v)) ∧
      (∀ q : Q,
        finiteCoordinateReduction A B r l t ((idealNormalSubmoduleDivided A I σ F1 l t U) q) =
          (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t V)
            (idealNormalSubmoduleReduction A B r I IB l t (wittCoordinateAuxiliaryIdeal_preimage p k n) q)) ∧
      (∀ v : P,
        finiteCoordinateReduction A B r l t ((idealNormalFrobenius A σ θ l t U) v) =
          (idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t V)
            (finiteCoordinateReduction A B r l t v)) := by
  have hex := wittCoordinateNormalAutomorphism_exists_lift p k n hn l t V
  rcases hex with ⟨U, hU⟩
  exact ⟨U, hU,
    wittCoordinateAuxiliaryNormal_submodule_divided_reduction p k n hn l t U V hU,
    wittCoordinateAuxiliaryNormal_frobenius_reduction p k n l t U V hU⟩

end VasiuICM
