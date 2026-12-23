import RequestProject.Vasiu.StandardModularPeriodMarkingRecovery
import RequestProject.Vasiu.StandardModularPeriodClassifierEquivariance
import RequestProject.Vasiu.LatticeJSurjectivity
import RequestProject.Vasiu.StandardModularPeriodCoordinate

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass
open StandardModularPeriodCoordinate StandardModularEllipticLattice
open StandardModularPeriodJInvariant StandardModularLatticeDiscriminant
open StandardModularFineLevelThreeScheme WeierstrassCurve
noncomputable section

theorem exists_period_model (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ (J : HodgeDomain) (V : VariableChange ℂ), V • model J = W := by
  obtain ⟨tau, htau⟩ := LatticeJSurjectivity.jTau_surjective W.j
  let J := hodgePointOfPeriod ⟨(tau : ℂ), ne_of_gt tau.im_pos⟩
  have hp : periodPair J = EisensteinTauLattice.tauPair tau := by
    simp only [periodPair, J, period_hodgePointOfPeriod, EisensteinTauLattice.tauPair]
  letI : (model J).IsElliptic := periodPair_model_isElliptic (periodPair J)
  letI : (periodModel (periodPair J)).IsElliptic := periodPair_model_isElliptic (periodPair J)
  have hj : (model J).j = W.j := by
    change latticeJInvariant
      (Quotient.mk StandardModularEllipticLatticeModuli.periodLatticeSetoid (periodPair J)) = W.j
    rw [hp]
    exact htau
  obtain ⟨V,hV⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (model J) W hj
  exact ⟨J,V,hV⟩

theorem exists_period_fibre_marking (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    ∃ (J : HodgeDomain) (V : VariableChange ℂ) (x0 y0 x1 y1 : ℂ),
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        addOrderOf (Affine.Point.some _ _ hP) = 3 ∧
        addOrderOf (Affine.Point.some _ _ hQ) = 3 ∧ x1 ≠ x0 ∧
        V • model J = fibreCurve phi ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = phi c ∧ variableChangeY V x1 y1 = phi (b+c) := by
  let W : WeierstrassCurve ℂ := fibreCurve phi
  obtain ⟨J,V,hV⟩ := exists_period_model W
  have hW : V⁻¹ • W = model J :=
    (congrArg (fun W : WeierstrassCurve ℂ => V⁻¹ • W) hV).symm.trans
      (inv_smul_smul V (model J))
  have hP0 : W.toAffine.Nonsingular (0 : ℂ) (0 : ℂ) := by
    simpa only [firstLevelPoint, map_zero] using!
      firstLevelPoint_map_nonsingular (phi : CoordinateRing →+* ℂ)
  have hP03 : addOrderOf (Affine.Point.some _ _ hP0) = 3 := by
    simpa only [firstLevelPointInFiber, firstLevelPoint, map_zero] using!
      firstLevelPointInFiber_addOrderOf_eq_three (phi : CoordinateRing →+* ℂ)
  have hQ0 : W.toAffine.Nonsingular (phi c) (phi (b+c)) :=
    secondLevelPoint_map_nonsingular (phi : CoordinateRing →+* ℂ)
  have hQ03 : addOrderOf (Affine.Point.some _ _ hQ0) = 3 :=
    secondLevelPointInFiber_addOrderOf_eq_three (phi : CoordinateRing →+* ℂ)
  obtain ⟨hPv,hPv3⟩ := variableChange_preserves_order_three
    (W := W) hP0 hP03 V⁻¹
  obtain ⟨hQv,hQv3⟩ := variableChange_preserves_order_three
    (W := W) hQ0 hQ03 V⁻¹
  obtain ⟨hP,hP3⟩ := exists_nonsingular_addOrderOf_three_of_eq hW hPv3
  obtain ⟨hQ,hQ3⟩ := exists_nonsingular_addOrderOf_three_of_eq hW hQv3
  refine ⟨J,V,_,_,_,_,hP,hQ,hP3,hQ3,?_,hV,?_,?_,?_,?_⟩
  · intro hx
    have hc := congrArg (variableChangeX V) hx
    simp only [← variableChangeX_mul, mul_inv_cancel, variableChangeX_one] at hc
    exact fibre_c_ne_zero (phi : CoordinateRing →+* ℂ) hc
  · rw [← variableChangeX_mul, mul_inv_cancel, variableChangeX_one]
  · rw [← variableChangeY_mul, mul_inv_cancel, variableChangeY_one]
  · rw [← variableChangeX_mul, mul_inv_cancel, variableChangeX_one]
  · rw [← variableChangeY_mul, mul_inv_cancel, variableChangeY_one]

theorem residualPeriodClassifyingMap_surjective :
    Function.Surjective (fun x : HodgeDomain × ResidualLevelThreeBasis =>
      residualPeriodClassifyingMap x.1 x.2) := by
  intro phi
  obtain ⟨J,V,x0,y0,x1,y1,hP,hQ,hP3,hQ3,hx,hV,h0x,h0y,h1x,h1y⟩ :=
    exists_period_fibre_marking phi
  let P : periodThreeTorsion J := ⟨Affine.Point.some _ _ hP, by
    change (3 : ℕ) • Affine.Point.some _ _ hP = 0
    rw [← hP3]
    exact addOrderOf_nsmul_eq_zero _⟩
  let Q : periodThreeTorsion J := ⟨Affine.Point.some _ _ hQ, by
    change (3 : ℕ) • Affine.Point.some _ _ hQ = 0
    rw [← hQ3]
    exact addOrderOf_nsmul_eq_zero _⟩
  have hp : P ≠ 0 := fun h => Affine.Point.some_ne_zero hP (congrArg Subtype.val h)
  have hq : Q ≠ 0 := fun h => Affine.Point.some_ne_zero hQ (congrArg Subtype.val h)
  have hpq : P ≠ Q := by
    intro h
    have he : Affine.Point.some _ _ hP = Affine.Point.some _ _ hQ := congrArg Subtype.val h
    rw [Affine.Point.some.injEq] at he
    exact hx he.1.symm
  have hn : P ≠ -Q := by
    intro h
    have he : Affine.Point.some _ _ hP = -Affine.Point.some _ _ hQ := congrArg Subtype.val h
    rw [Affine.Point.neg_some, Affine.Point.some.injEq] at he
    exact hx he.1.symm
  obtain ⟨g,hg0,hg1⟩ := exists_residualPeriodPoint_basis J P Q hp hq hpq hn
  refine ⟨(J,g), ?_⟩
  obtain ⟨U,x0',y0',x1',y1',hP',hQ',hp',hq',hU,hu0,hu1,hu2,hu3⟩ :=
    residualPeriodClassifyingMap_spec J g
  have he0 : Affine.Point.some _ _ hP' = Affine.Point.some _ _ hP := hp'.trans hg0
  have he1 : Affine.Point.some _ _ hQ' = Affine.Point.some _ _ hQ := hq'.trans hg1
  rw [Affine.Point.some.injEq] at he0 he1
  obtain ⟨rfl,rfl⟩ := he0
  obtain ⟨rfl,rfl⟩ := he1
  exact classifyingMap_unique _ _ hU hu0 hu1 hu2 hu3 hV h0x h0y h1x h1y

end
end VasiuICM.StandardModularPeriodUniformization

