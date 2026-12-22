import RequestProject.Reuse.WittFinTwoDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k

theorem wittFinTwoDividedFrobenius_add (z w : Ideal.span {E}) :
    wittFinTwoDividedFrobenius p k (z + w) =
      wittFinTwoDividedFrobenius p k z + wittFinTwoDividedFrobenius p k w :=
  map_add _ _ _

theorem wittFinTwoDividedFrobenius_smul (a : S) (z : Ideal.span {E}) :
    wittFinTwoDividedFrobenius p k (a • z) = σ a * wittFinTwoDividedFrobenius p k z :=
  (wittFinTwoDividedFrobenius p k).map_smulₛₗ a z

theorem wittFinTwoDividedFrobenius_span_range :
    Submodule.span S (Set.range (wittFinTwoDividedFrobenius p k)) = ⊤ := by
  apply top_unique
  intro a _
  have h1 : (1 : S) ∈ Submodule.span S (Set.range (wittFinTwoDividedFrobenius p k)) :=
    Submodule.subset_span ⟨principalIdealGenerator S E, wittFinTwoDividedFrobenius_generator p k⟩
  simpa only [smul_eq_mul, mul_one] using!
    (Submodule.span S (Set.range (wittFinTwoDividedFrobenius p k))).smul_mem a h1

end VasiuICM
