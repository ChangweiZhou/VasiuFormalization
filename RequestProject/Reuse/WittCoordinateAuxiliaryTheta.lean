import RequestProject.Reuse.WittCoordinateAuxiliaryProjection

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateAuxiliary_theta_relation (n : ℕ) (hn : 1 ≤ n)
    (z : ↥(Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))) :
    wittCoordinateQuotientFrobenius p k (n+1) (z : S ⧸ J^(n+1)) =
      wittCoordinateQuotientFrobenius p k (n+1) (Ideal.Quotient.mk (J^(n+1)) E) *
        (wittCoordinateAuxiliaryFrameData p k n hn).divided z := by
  obtain ⟨⟨h,t⟩,rfl⟩ := submoduleSupAddition_surjective _ _ _ _ z
  change wittCoordinateQuotientFrobenius p k (n+1) ((h : S ⧸ J^(n+1)) + t) =
    _ * wittCoordinateAuxiliaryDivided p k n hn _
  rw [map_add,wittCoordinateAuxiliaryKernel_frobenius_zero p k n hn t,add_zero,
    wittCoordinateAuxiliaryDivided_add]
  exact regularPrincipalDividedFrobenius_relation _ _ _ _ h

end VasiuICM
