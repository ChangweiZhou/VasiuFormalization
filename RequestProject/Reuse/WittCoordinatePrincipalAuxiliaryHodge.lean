import RequestProject.Reuse.FrameKernelSubmoduleCertificate
import RequestProject.Reuse.IdealNormalHodgeFactor
import RequestProject.Reuse.WittCoordinatePrincipalAuxiliaryRestriction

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

theorem wittCoordinatePrincipalAuxiliary_standardHodge :
    IsCompl (idealNormalHodgeLeft A H l t)
      (LinearMap.range (LinearMap.inr (A ⧸ H) (l → A ⧸ H) (t → A ⧸ H))) ∧
    (idealNormalHodgeLeft A H l t).comap (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) =
      LinearMap.range (idealNormalInclusion A H l t) ∧
    (LinearMap.range (idealNormalInclusion A H l t)).map (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) =
      idealNormalHodgeLeft A H l t ∧
    (LinearMap.range (idealNormalInclusion A I l t)).map (finiteCoordinateReduction A (A ⧸ I) (Ideal.Quotient.mk I) l t) =
      idealNormalHodgeLeft A I l t ∧
    Set.image (finiteCoordinateReduction (A ⧸ H) (A ⧸ I) (Ideal.Quotient.factor (show H ≤ I from le_sup_left)) l t)
      (idealNormalHodgeLeft A H l t : Set ((l → A ⧸ H) × (t → A ⧸ H))) =
      (idealNormalHodgeLeft A I l t : Set ((l → A ⧸ I) × (t → A ⧸ I))) ∧
    LinearMap.ker (finiteCoordinateReduction A (A ⧸ H) (Ideal.Quotient.mk H) l t) =
      idealModuleProduct A P H :=
  ⟨idealNormalHodgeLeft_complement A H l t,
    idealNormalHodgeLeft_preimage A H l t,
    idealNormalHodgeLeft_image A H l t,
    idealNormalHodgeLeft_image A I l t,
    idealNormalHodgeLeft_factor_image A H I (show H ≤ I from le_sup_left) l t,
    idealNormalHodgeReduction_kernel A H l t⟩

end VasiuICM
