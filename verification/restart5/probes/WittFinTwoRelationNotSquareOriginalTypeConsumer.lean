import RequestProject.Reuse.WittFinTwoRelationNotSquare
noncomputable section
namespace VasiuICM
example :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p],
    let S := MvPowerSeries (Fin 2) (WittVector p k)
    ((p : S) - MvPowerSeries.X (0 : Fin 2)) ∉ (IsLocalRing.maximalIdeal S)^2 :=
  wittFinTwoRelation_not_mem_maximalIdeal_sq
end VasiuICM
