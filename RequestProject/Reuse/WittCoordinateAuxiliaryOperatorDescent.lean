import RequestProject.Reuse.WittCoordinateAuxiliarySubmoduleReduction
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

theorem wittCoordinateAuxiliaryNormal_exists_operator_descent
    (D : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ V : PB ≃ₗ[B] PB,
      (∀ q : LinearMap.range (idealNormalInclusion A I l t),
        finiteCoordinateReduction A B r l t (D q) =
          idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) l t V
            (idealNormalSubmoduleReduction A B r I IB l t (wittCoordinateAuxiliaryIdeal_preimage p k n) q)) ∧
      (∀ v : P, finiteCoordinateReduction A B r l t (F v) =
        idealNormalFrobenius B τ (τ (Ideal.Quotient.mk (J^n) E)) l t V (finiteCoordinateReduction A B r l t v)) := by
  have hnormal := wittCoordinateAuxiliaryNormal_exists_recovery p k n hn l t D F hact hD
  obtain ⟨U,hDU,hFU⟩ := hnormal
  let V := finiteCoordinateAutomorphismReduction A B r l t U
  have hU := finiteCoordinateAutomorphismReduction_readback A B r l t U
  refine ⟨V,?_,?_⟩
  · intro q
    have he := congrArg (fun m => finiteCoordinateReduction A B r l t (m q)) hDU
    exact he.symm.trans (wittCoordinateAuxiliaryNormal_submodule_divided_reduction p k n hn l t U V hU q)
  · intro v
    have he := congrArg (fun m => finiteCoordinateReduction A B r l t (m v)) hFU
    exact he.symm.trans (wittCoordinateAuxiliaryNormal_frobenius_reduction p k n l t U V hU v)

end VasiuICM
