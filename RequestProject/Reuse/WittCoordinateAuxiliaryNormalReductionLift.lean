import RequestProject.Reuse.IdealNormalReductionLift
import RequestProject.Reuse.WittCoordinateAuxiliaryIdealPreimage

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))
variable (n : ℕ) (l t : Type*)
local notation "A" => S ⧸ J^(n+1)
local notation "I" => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n)
local notation "P" => ((l → A) × (t → A))
local notation "B" => S ⧸ J^n
local notation "IB" => Ideal.span {Ideal.Quotient.mk (J^n) E}
variable (l2 t2 : Type*) [Fintype l] [Fintype t]

theorem wittCoordinateAuxiliaryNormal_exists_reduction_lift
    (g : ((l → B) × (t → B)) →ₗ[B] ((l2 → B) × (t2 → B)))
    (hg : ∀ v ∈ LinearMap.range (idealNormalInclusion B IB l t),
      g v ∈ LinearMap.range (idealNormalInclusion B IB l2 t2)) :
    ∃ h : P →ₗ[A] ((l2 → A) × (t2 → A)),
      (finiteCoordinateReduction A B (wittCoordinateQuotientStep p k n) l2 t2).comp h =
        g.comp (finiteCoordinateReduction A B (wittCoordinateQuotientStep p k n) l t) ∧
      ∀ v ∈ LinearMap.range (idealNormalInclusion A I l t),
        h v ∈ LinearMap.range (idealNormalInclusion A I l2 t2) :=
  idealNormalReduction_exists_lift A B (wittCoordinateQuotientStep p k n)
    (wittCoordinateQuotientStep_surjective p k n) I IB l t l2 t2
    (wittCoordinateAuxiliaryIdeal_preimage p k n) g hg

end VasiuICM
