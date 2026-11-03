import RequestProject.Reuse.WittCoordinateQuotientFrame
import RequestProject.Reuse.IdealNormalGivenOperatorsRecovery

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^n
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^n) E}
local notation "P" => ((l → A) × (t → A))
local notation "σ" => wittCoordinateQuotientFrobenius p k n
local notation "θ" => σ (Ideal.Quotient.mk (J^n) E)

theorem wittCoordinatePrincipalNormal_exists_recovery
    (D : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = ((wittCoordinateQuotientFrameData p k n).divided) a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ U : P ≃ₗ[A] P, idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) l t U = D ∧
      idealNormalFrobenius A σ θ l t U = F := by
  refine ⟨idealNormalGivenAutomorphism A I σ l t ((wittCoordinateQuotientFrameData p k n).divided) D F hact hD, ?_⟩
  exact idealNormalGivenOperators_recover A I σ l t ((wittCoordinateQuotientFrameData p k n).divided) D F hact hD θ
    (regularPrincipalDividedFrobenius_relation A (Ideal.Quotient.mk (J^n) E) (wittCoordinateQuotient_relation_regular p k n) σ)
    (principalIdealGenerator A (Ideal.Quotient.mk (J^n) E))
    (regularPrincipalDividedFrobenius_generator A (Ideal.Quotient.mk (J^n) E) (wittCoordinateQuotient_relation_regular p k n) σ)

end VasiuICM
