import RequestProject.Reuse.WittCoordinateAuxiliaryWindowNormalOperators
import RequestProject.Reuse.NormalOriginalSourceSquares
import RequestProject.Reuse.NormalOriginalSourceBaseChange
import RequestProject.Reuse.WittCoordinateAuxiliaryNormalObjectLift

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ)
local notation "A" => S ⧸ J^(n+1)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
variable (P L T : Type*) [AddCommGroup P] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]
  [AddCommGroup L] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) L] [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) T]
  [Module.Finite (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P] [Module.Projective (MvPowerSeries (Fin 2) (WittVector p k) ⧸ (Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) (WittVector p k))))^(n+1)) P]

variable (hn : 1 ≤ n)
local notation "σ" => wittCoordinateQuotientFrobenius p k (n+1)
local notation "F1" => wittCoordinateAuxiliaryDivided p k n hn
local notation "θ" => σ (Ideal.Quotient.mk (J^(n+1)) E)

local notation "B" => S ⧸ J^n
local notation "IB" => Ideal.span {Ideal.Quotient.mk (J^n) E}
local notation "ρ" => wittCoordinateQuotientStep p k n
local notation "τ" => wittCoordinateQuotientFrobenius p k n
local notation "θB" => τ (Ideal.Quotient.mk (J^n) E)

theorem wittCoordinateAuxiliaryOriginalWindow_exists_reduction
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
    ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
    ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : Q, (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) (D q) = (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) ((normalOriginalSourceQReduction A B ρ I IB (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) q)) ∧
      (∀ v : P, (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) (F v) = (idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) ((normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) v)) ∧
      (LinearMap.range (idealNormalInclusion B IB (Fin r) (Fin s))).comap (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) = Q ∧
      Function.Surjective (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) ∧ Function.Surjective (normalOriginalSourceQReduction A B ρ I IB (Fin r) (Fin s) P Q e hc (wittCoordinateAuxiliaryIdeal_preimage p k n)) ∧
      (letI := ringHomTensorAddCommGroup A B ρ P
       letI := ringHomTensorTargetModule A B ρ P
       ∃ tensorEquiv : ringHomTensorCarrier A B ρ P ≃ₗ[B] ((Fin r → B) × (Fin s → B)),
         ∀ b v, tensorEquiv (ringHomTensorTmul A B ρ P b v) = b • (normalOriginalSourceReduction A B ρ (Fin r) (Fin s) P e) v) := by
  have hex := wittCoordinateAuxiliaryWindow_exists_normalOperators p k n P L T hn Q d hQ D F hact hD
  rcases hex with ⟨r,s,e,hc,U,heD,heF⟩
  refine ⟨r,s,e,hc,U,?_,?_,?_,?_,?_,?_⟩
  · exact normalOriginalSource_divided_square A B ρ I IB (Fin r) (Fin s) P Q e hc
      (wittCoordinateAuxiliaryIdeal_preimage p k n) σ τ (idealNormalSubmoduleDivided A I σ F1 (Fin r) (Fin s) U) (idealNormalSubmoduleDivided B IB τ ((wittCoordinateQuotientFrameData p k n).divided) (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) D heD
      (wittCoordinateAuxiliaryNormal_submodule_divided_reduction p k n hn (Fin r) (Fin s) U (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)
        (finiteCoordinateAutomorphismReduction_readback A B ρ (Fin r) (Fin s) U))
  · exact normalOriginalSource_frobenius_square A B ρ (Fin r) (Fin s) P e σ τ (idealNormalFrobenius A σ θ (Fin r) (Fin s) U) (idealNormalFrobenius B τ θB (Fin r) (Fin s) (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)) F heF
      (wittCoordinateAuxiliaryNormal_frobenius_reduction p k n (Fin r) (Fin s) U (finiteCoordinateAutomorphismReduction A B ρ (Fin r) (Fin s) U)
        (finiteCoordinateAutomorphismReduction_readback A B ρ (Fin r) (Fin s) U))
  · exact normalOriginalSourceReduction_preimage A B ρ I IB (Fin r) (Fin s) P Q e hc
      (wittCoordinateAuxiliaryIdeal_preimage p k n)
  · exact normalOriginalSourceReduction_surjective A B ρ (Fin r) (Fin s) P e (wittCoordinateQuotientStep_surjective p k n)
  · exact normalOriginalSourceQReduction_surjective A B ρ I IB (Fin r) (Fin s) P Q e hc
      (wittCoordinateAuxiliaryIdeal_preimage p k n) (wittCoordinateQuotientStep_surjective p k n)
  · letI := ringHomTensorAddCommGroup A B ρ P
    letI := ringHomTensorTargetModule A B ρ P
    exact ⟨normalOriginalSourceBaseChange A B ρ (Fin r) (Fin s) P e,
      normalOriginalSourceBaseChange_tmul A B ρ (Fin r) (Fin s) P e⟩

end VasiuICM
