import RequestProject.Reuse.WittNormalizedQuotientVanishing

noncomputable section
universe u v
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type v) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "K" => MvPowerSeries (Fin 2) k
local notation "ρ" => wittPowerSeriesReduction 2 p k
local notation "σ" => wittPowerSeriesFrobenius 2 p k

/-- Module-side Lemma11 conclusion only. It does not construct Breuil modules from group schemes. -/
def FinTwoStrictFrobeniusVanishing : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module S M] (n : ℕ) (f : S),
    (∀ m : M, (p : S) ^ n • m = 0) →
    f ∉ Ideal.span {(p : S)} → (∀ m : M, f • m = 0) →
    letI := ringHomTensorAddCommGroup S S σ M
    letI := ringHomTensorTargetModule S S σ M
    letI := ringHomTensorAddCommGroup S K ρ M
    letI := ringHomTensorTargetModule S K ρ M
    letI := ringHomTensorAddCommGroup S K ρ (ringHomTensorCarrier S S σ M)
    letI := ringHomTensorTargetModule S K ρ (ringHomTensorCarrier S S σ M)
    letI := powerSeriesFrobeniusTensorAddCommGroup 2 p k (ringHomTensorCarrier S K ρ M)
    letI := powerSeriesFrobeniusTensorTargetModule 2 p k (ringHomTensorCarrier S K ρ M)
    ∀ φ : M →ₗ[S] ringHomTensorCarrier S S σ M,
      (∀ z : ringHomTensorCarrier S S σ M ⧸ LinearMap.range φ,
        ((p : S) - MvPowerSeries.X 0) • z = 0) → Subsingleton M

local notation "Q" => S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}
local instance finTwoStrictQuotientSelfAction : MulAction Q Q := Monoid.toMulAction _

theorem finTwoStrictFrobeniusVanishing_of_ramification
    (m : Ideal (S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}))
    (hX : ∀ j : Fin 2, Ideal.Quotient.mk _ (MvPowerSeries.X j) ∈ m)
    (hp : (p : S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}) ∉
      (m ^ (p - 1) : Ideal (S ⧸ Ideal.span {((p : S) - MvPowerSeries.X 0)}))) :
    FinTwoStrictFrobeniusVanishing.{u} p k := by
  intro M _ _ n f hpower hf hkill
  exact wittNormalizedQuotient_vanishing 2 p k M n f (MvPowerSeries.X 0)
    hpower hf hkill (MvPowerSeries.constantCoeff_X 0) m hX hp

end VasiuICM
