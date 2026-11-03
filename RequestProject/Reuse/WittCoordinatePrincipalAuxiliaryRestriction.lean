import RequestProject.Reuse.FrameKernelSubmoduleCertificate
import RequestProject.Reuse.WittCoordinatePrincipalAuxiliaryDividedRestriction
import RequestProject.Reuse.IdealNormalIdealEnlargementOperators
import RequestProject.Reuse.WittCoordinateAuxiliaryFrame
import RequestProject.Reuse.WittCoordinatePrincipalNormalRecovery

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
local notation "E" => ((p:S) - MvPowerSeries.X (0:Fin 2))
variable (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => S ⧸ J^(n+1)
local notation "H" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}
local notation "I" => H ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "P" => ((l → A) × (t → A))
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)

theorem wittCoordinatePrincipalAuxiliary_normal_restriction (U : P ≃ₗ[A] P) :
    (LinearMap.range (idealNormalInclusion A H l t) ⊔ idealModuleProduct A P I =
      LinearMap.range (idealNormalInclusion A I l t)) ∧
    (∀ q : LinearMap.range (idealNormalInclusion A H l t),
      idealNormalSubmoduleDivided A I σ (wittCoordinateAuxiliaryDivided p k n hn) l t U
        (idealNormalIdealInclusion A H I (show H ≤ I from le_sup_left) l t q) =
      idealNormalSubmoduleDivided A H σ ((wittCoordinateQuotientFrameData p k (n+1)).divided) l t U q) ∧
    Submodule.span A (Set.range (idealNormalSubmoduleDivided A H σ
      ((wittCoordinateQuotientFrameData p k (n+1)).divided) l t U)) = ⊤ := by
  refine ⟨idealNormalIdealEnlargement_sup A H I (show H ≤ I from le_sup_left) l t, ?_, ?_⟩
  · exact idealNormalSubmoduleDivided_ideal_restriction A H I (show H ≤ I from le_sup_left) l t σ
      ((wittCoordinateQuotientFrameData p k (n+1)).divided) (wittCoordinateAuxiliaryDivided p k n hn)
      (wittCoordinatePrincipalAuxiliary_divided_restriction p k n hn) U
  · exact idealNormalSubmoduleDivided_span A H σ
      ((wittCoordinateQuotientFrameData p k (n+1)).divided) l t
      (principalIdealGenerator A (Ideal.Quotient.mk (J^(n+1)) E))
      (regularPrincipalDividedFrobenius_generator A (Ideal.Quotient.mk (J^(n+1)) E)
        (wittCoordinateQuotient_relation_regular p k (n+1)) σ) U

end VasiuICM
