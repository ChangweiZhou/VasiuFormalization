import RequestProject.External.FLT.LatticeUniformization.Theorems.Thm_PeriodPair_exists_variableChange_smul_weierstrassCurve_eq
import RequestProject.Vasiu.StandardModularPeriodCoordinate

/-!
# Every complex elliptic curve is a represented period model

Bridge between the FLT-ported complex uniformization statements
(`PeriodPair.jLattice_surjective`,
`PeriodPair.exists_variableChange_smul_weierstrassCurveFLT_eq`) and Vasiu's represented
period curves `StandardModularPeriodWeierstrass.model J`, the curves on which the marked
period comparison (`StandardModularMarkedPeriodComparison`, `PeriodArbitraryLevelTorsion`)
constructs its explicit ordered level-`N` torsion bases.

Main result:

* `exists_hodgeDomain_variableChange_smul_model_eq` — every elliptic curve `E` over `ℂ` is a
  Weierstrass variable change of the represented model `model J` of an actual Hodge point `J`,
  whose period lattice is `⟨1, τ⟩` with `τ` in the upper half plane.

This is a curve-level statement: transport of a chosen level-`N` basis of `E` along the
variable change is not asserted here.
-/

namespace VasiuICM
namespace ComplexEllipticPeriodModelSurjectivity

open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open StandardModularHodgePeriod StandardModularPeriodCoordinate

noncomputable section

/-- The represented period pair of the Hodge point with period `τ ∈ ℍ` is `⟨1, τ⟩`. -/
theorem periodPair_hodgePointOfPeriod (τ : UpperHalfPlane) :
    periodPair (hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩) =
      EisensteinTauLattice.tauPair τ := by
  have h : period (hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩) = (τ : ℂ) :=
    period_hodgePointOfPeriod _
  cases hP : periodPair (hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩) with
  | mk ω₁ ω₂ indep =>
    have h1 : ω₁ = 1 := by
      have := periodPair_ω₁ (hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩)
      rw [hP] at this; exact this
    have h2 : ω₂ = (τ : ℂ) := by
      have := periodPair_ω₂ (hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩)
      rw [hP, h] at this; exact this
    subst h1 h2
    rfl

/-- **Every complex elliptic curve is a variable change of a represented period model.** -/
theorem exists_hodgeDomain_variableChange_smul_model_eq (E : WeierstrassCurve ℂ)
    [E.IsElliptic] :
    ∃ (J : HodgeDomain) (C : WeierstrassCurve.VariableChange ℂ), C • model J = E := by
  obtain ⟨τ, hτ⟩ := LatticeJSurjectivity.jTau_surjective E.j
  set J := hodgePointOfPeriod ⟨(τ : ℂ), τ.im_pos.ne'⟩
  have hL : periodPair J = EisensteinTauLattice.tauPair τ := periodPair_hodgePointOfPeriod τ
  have hΔ : (periodPair J).DiscriminantNeZero :=
    StandardModularLatticeDiscriminant.lattice_delta_ne_zero _
  have hmodel : model J = (periodPair J).weierstrassCurveFLT := rfl
  haveI : (model J).IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr (hmodel ▸ hΔ.weierstrassCurveFLT_Δ_ne_zero)⟩
  have hjL : (periodPair J).jLattice = E.j := by
    rw [hL, ← hτ, LatticeJSurjectivity.jTau_eq]
    rfl
  have hjE : (model J).j = E.j := by
    rw [← hjL, (periodPair J).jLattice_eq_c₄_pow_three_div_Δ, WeierstrassCurve.j,
      div_eq_mul_inv, mul_comm, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    rfl
  exact ⟨J, WeierstrassCurve.exists_variableChange_of_j_eq (model J) E hjE⟩

end

end ComplexEllipticPeriodModelSurjectivity
end VasiuICM
