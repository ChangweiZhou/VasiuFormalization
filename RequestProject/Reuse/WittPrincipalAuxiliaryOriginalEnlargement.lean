import RequestProject.Reuse.WittCoordinatePrincipalWindowNormalOperators
import RequestProject.Reuse.NormalCoordinateIdealEnlargement
import RequestProject.Reuse.NormalCoordinateRealizationRestriction
import RequestProject.Reuse.WittCoordinatePrincipalAuxiliaryRestriction
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalCertificates
import RequestProject.Reuse.NormalCoordinateOperatorTransport
import RequestProject.Reuse.WittCoordinatePrincipalNormalRecovery
import RequestProject.Reuse.WittCoordinateQuotientLocal

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^(n+1)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "H" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "I" => H ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

include hn

theorem wittPrincipalAuxiliaryOriginal_exists_enlargement
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (H • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : H) (v : P) (q : Q), (q:P) = (a:A) • v →
      D q = (wittCoordinateQuotientFrameData p k (n+1)).divided a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ DI : ↥(Q ⊔ idealModuleProduct A P I) →ₛₗ[σ] P,
      (∀ q : Q, DI (Submodule.inclusion (show Q ≤ Q ⊔ idealModuleProduct A P I from le_sup_left) q) = D q) ∧
      (∀ (a : ↥I) (v : P) (q : ↥(Q ⊔ idealModuleProduct A P I)),
        (q:P) = (a:A) • v → DI q = wittCoordinateAuxiliaryDivided p k n hn a • F v) ∧
      Submodule.span A (Set.range DI) = ⊤ ∧
      (∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
        (Q ⊔ idealModuleProduct A P I).comap e.toLinearMap =
          LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s))) := by
  have hp := wittCoordinatePrincipalWindow_exists_normalOperators p k (n+1) P L T
    (Nat.succ_le_succ (Nat.zero_le n)) Q d hQ D F hact hD
  rcases hp with ⟨r,s,e,hc,U,hDU,hFU⟩
  have hcI := normalCoordinateIdealEnlargement_preimage A P H I
    (show H ≤ I from le_sup_left) (Fin r) (Fin s) Q e hc
  let D0I := idealNormalSubmoduleDivided A I σ (wittCoordinateAuxiliaryDivided p k n hn)
    (Fin r) (Fin s) U
  let DI := normalCoordinateDividedRealization A P I (Fin r) (Fin s)
    (Q ⊔ idealModuleProduct A P I) e hcI σ D0I
  refine ⟨DI, ?_, ?_, ?_, r,s,e,hcI⟩
  · intro q
    exact normalCoordinateDividedRealization_restriction A P H I
      (show H ≤ I from le_sup_left) (Fin r) (Fin s) Q
      (Q ⊔ idealModuleProduct A P I) (show Q ≤ Q ⊔ idealModuleProduct A P I from le_sup_left)
      e hc hcI σ _ D0I D
      (wittCoordinatePrincipalAuxiliary_normal_restriction p k n hn (Fin r) (Fin s) U).2.1 hDU q
  · intro a v q hq
    exact normalCoordinateDividedRealization_action A P I (Fin r) (Fin s)
      (Q ⊔ idealModuleProduct A P I) e hcI σ D0I
      (idealNormalFrobenius A σ θ (Fin r) (Fin s) U) F
      (wittCoordinateAuxiliaryDivided p k n hn) hFU
      (wittCoordinateAuxiliaryNormal_ideal_action p k n hn (Fin r) (Fin s) U) a v q hq
  · exact normalCoordinateDividedRealization_span A P I (Fin r) (Fin s)
      (Q ⊔ idealModuleProduct A P I) e hcI σ D0I
      (wittCoordinateAuxiliaryNormal_submodule_span p k n hn (Fin r) (Fin s) U)
end VasiuICM
