import RequestProject.Reuse.WittCoordinateOriginalWindowLift
import RequestProject.Reuse.NormalOriginalReductionReadback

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

local notation "Up" => S ⧸ J^(n+1)
local notation "IU" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "ρ" => wittCoordinateQuotientStep p k n
local notation "σU" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "DU" => wittCoordinateAuxiliaryDivided p k n hn
local notation "θU" => σU (Ideal.Quotient.mk (J^(n+1)) E)

theorem wittCoordinatePrincipalWindow_exists_canonicalReadbacks
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = ((wittCoordinateQuotientFrameData p k n).divided) a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → Up) × (Fin s → Up)) ≃ₗ[Up] ((Fin r → Up) × (Fin s → Up)),
      (∀ q : LinearMap.range (idealNormalInclusion Up IU (Fin r) (Fin s)), (normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e) ((idealNormalSubmoduleDivided Up IU σU DU (Fin r) (Fin s) U) q) = D ((normalCoordinateOriginalQReduction Up A ρ IU I (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) q)) ∧
      (∀ v : ((Fin r → Up) × (Fin s → Up)), (normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e) ((idealNormalFrobenius Up σU θU (Fin r) (Fin s) U) v) = F ((normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e) v)) ∧
      Q.comap (normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e) = LinearMap.range (idealNormalInclusion Up IU (Fin r) (Fin s)) ∧
      Function.Surjective (normalCoordinateOriginalReduction Up A ρ (Fin r) (Fin s) P e) ∧ Function.Surjective (normalCoordinateOriginalQReduction Up A ρ IU I (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) ∧
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)), e ((idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) q) = D ((normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc) q)) ∧
      (∀ v : ((Fin r → A) × (Fin s → A)), e ((idealNormalFrobenius A σ θ (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) v) = F (e v)) := by
  have hex := wittCoordinatePrincipalWindow_exists_auxiliaryLift p k n P L T hn Q d hQ D F hact hD
  rcases hex with ⟨r, s, e, hc, U, hUD, hUF, hpre, hsurj, hqsurj⟩
  refine ⟨r, s, e, hc, U, hUD, hUF, hpre, hsurj, hqsurj, ?_, ?_⟩
  · exact normalOriginalReduction_divided_readback Up A ρ IU I (Fin r) (Fin s) P Q e hc
      (wittCoordinateAuxiliaryIdeal_preimage p k n) σU σ (wittCoordinateQuotientStep_surjective p k n)
      (idealNormalSubmoduleDivided Up IU σU DU (Fin r) (Fin s) U)
      (idealNormalSubmoduleDivided A I σ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) D
      (wittCoordinateAuxiliaryNormal_submodule_divided_reduction p k n hn (Fin r) (Fin s) U
        (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)
        (finiteCoordinateAutomorphismReduction_readback Up A ρ (Fin r) (Fin s) U)) hUD
  · exact normalOriginalReduction_frobenius_readback Up A ρ (Fin r) (Fin s) P e σU σ
      (wittCoordinateQuotientStep_surjective p k n)
      (idealNormalFrobenius Up σU θU (Fin r) (Fin s) U)
      (idealNormalFrobenius A σ θ (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)) F
      (wittCoordinateAuxiliaryNormal_frobenius_reduction p k n (Fin r) (Fin s) U
        (finiteCoordinateAutomorphismReduction Up A ρ (Fin r) (Fin s) U)
        (finiteCoordinateAutomorphismReduction_readback Up A ρ (Fin r) (Fin s) U)) hUF

end VasiuICM
