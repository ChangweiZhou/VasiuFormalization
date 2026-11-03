import RequestProject.Reuse.WittCoordinateAuxiliaryNormalRecovery
import RequestProject.Reuse.WittCoordinateAuxiliaryKernel
import RequestProject.Reuse.FrameKernelSubmoduleCertificate
import RequestProject.Reuse.WittCoordinateAuxiliaryDividedKernelZero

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

local notation "K" => Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)

include hn

theorem wittCoordinateAuxiliaryNormal_frobenius_kernel (F : P →ₛₗ[σ] P) :
    idealModuleProduct A P K ≤ LinearMap.ker F :=
  idealModuleProduct_frobenius_kernel A P σ K
    (fun a ha => wittCoordinateAuxiliaryKernel_frobenius_zero p k n hn ⟨a,ha⟩) F

theorem wittCoordinateAuxiliaryNormal_divided_kernel
    (D : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v) :
    idealModuleProduct A P K ≤
      (LinearMap.ker D).map (LinearMap.range (idealNormalInclusion A I l t)).subtype := by
  apply idealModuleProduct_divided_kernel A P σ I K le_sup_right F1
    (wittCoordinateAuxiliaryDivided_kernel_zero p k n hn)
    (LinearMap.range (idealNormalInclusion A I l t))
    (fun a v => (idealNormalSubmoduleScalarElement A I l t a v).property) D F
  exact hact

end VasiuICM
