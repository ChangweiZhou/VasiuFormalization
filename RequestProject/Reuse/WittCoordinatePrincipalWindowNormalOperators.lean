import RequestProject.Reuse.WittCoordinatePrincipalNormalPresentation
import RequestProject.Reuse.NormalCoordinateOperatorTransport
import RequestProject.Reuse.WittCoordinatePrincipalNormalRecovery
import RequestProject.Reuse.WittCoordinateQuotientLocal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^n
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^n) E}
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^n) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k n
local notation "θ" => σ (Ideal.Quotient.mk (J^n) E)

include hn

theorem wittCoordinatePrincipalWindow_exists_normalOperators
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = ((wittCoordinateQuotientFrameData p k n).divided) a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e ((idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) U) q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e ((idealNormalFrobenius A σ θ (Fin r) (Fin s) U) v) = F (e v)) := by
  have hp := wittCoordinatePrincipalNormal_exists_coordinatePresentation p k n hn P L T Q d hQ
  rcases hp with ⟨r, s, e, hc⟩
  let D0 := normalCoordinateDivided A P I (Fin r) (Fin s) Q e hc σ D
  let F0 := normalCoordinateFrobenius A P (Fin r) (Fin s) e σ F
  have hr := wittCoordinatePrincipalNormal_exists_recovery p k n (Fin r) (Fin s) D0 F0
    (normalCoordinateOperators_ideal_action A P I (Fin r) (Fin s) Q e hc σ ((wittCoordinateQuotientFrameData p k n).divided) D F hact)
    (normalCoordinateDivided_span A P I (Fin r) (Fin s) Q e hc σ D hD)
  rcases hr with ⟨U, hU, hUF⟩
  refine ⟨r, s, e, hc, U, ?_, ?_⟩
  · intro q
    exact (congrArg (fun f => e (f q)) hU).trans
      (normalCoordinateDivided_readback A P I (Fin r) (Fin s) Q e hc σ D q)
  · intro v
    exact (congrArg (fun f => e (f v)) hUF).trans
      (normalCoordinateFrobenius_readback A P (Fin r) (Fin s) e σ F v)

end VasiuICM
