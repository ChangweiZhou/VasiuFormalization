import RequestProject.Reuse.WittCoordinateAuxiliaryProjection

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateQuotientStep_principal_map (n : ℕ) :
    Ideal.map (wittCoordinateQuotientStep p k n) (Ideal.span {Ideal.Quotient.mk (J^(n+1)) E}) =
      Ideal.span {Ideal.Quotient.mk (J^n) E} := by
  rw [Ideal.map_span,Set.image_singleton,wittCoordinateQuotientStep_mk]

theorem wittCoordinateAuxiliaryIdeal_preimage (n : ℕ) :
    Ideal.comap (wittCoordinateQuotientStep p k n) (Ideal.span {Ideal.Quotient.mk (J^n) E}) =
      Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n) := by
  rw [← wittCoordinateQuotientStep_principal_map p k n,
    Ideal.comap_map_of_surjective _ (wittCoordinateQuotientStep_surjective p k n)]
  exact congrArg (fun K => Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ K)
    (wittCoordinateQuotientStep_kernel p k n)

end VasiuICM
