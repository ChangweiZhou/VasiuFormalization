import RequestProject.Reuse.WittCoordinateAuxiliaryNormalCertificates
import RequestProject.Reuse.IdealNormalGivenOperatorsRecovery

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

theorem wittCoordinateAuxiliaryNormal_exists_recovery
    (D : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ U : P ≃ₗ[A] P, idealNormalSubmoduleDivided A I σ F1 l t U = D ∧
      idealNormalFrobenius A σ θ l t U = F := by
  refine ⟨idealNormalGivenAutomorphism A I σ l t F1 D F hact hD, ?_⟩
  exact idealNormalGivenOperators_recover A I σ l t F1 D F hact hD θ
    (wittCoordinateAuxiliary_theta_relation p k n hn)
    (wittCoordinateAuxiliaryGenerator p k n) (wittCoordinateAuxiliaryGenerator_divided p k n hn)

end VasiuICM
