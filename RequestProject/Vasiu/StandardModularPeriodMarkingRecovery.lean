import RequestProject.Vasiu.StandardModularResidualPeriodMarking

namespace VasiuICM.StandardModularFineLevelThreeScheme
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

theorem addOrderOf_three_of_tangent {W : WeierstrassCurve K} {x y : K}
    (hns : W.toAffine.Nonsingular x y)
    (hy : y ≠ W.toAffine.negY x y)
    (ht : W.toAffine.addX x x (W.toAffine.slope x x y y) = x) :
    addOrderOf (Point.some _ _ hns) = 3 := by
  have hY : W.toAffine.negAddY x x y (W.toAffine.slope x x y y) = y := by
    simp only [negAddY, ht, sub_self, mul_zero, zero_add]
  have hd : Point.some _ _ hns + Point.some _ _ hns = -Point.some _ _ hns := by
    rw [Point.add_self_of_Y_ne' hy]
    congr 1
    rw [Point.some.injEq]
    exact ⟨ht,hY⟩
  apply (addOrderOf_eq_prime_iff (p := 3)).mpr
  refine ⟨?_, Point.some_ne_zero hns⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul, hd, neg_add_cancel]

theorem variableChange_preserves_order_three {W : WeierstrassCurve K}
    {x y : K} (hns : W.toAffine.Nonsingular x y)
    (h3 : addOrderOf (Point.some _ _ hns) = 3) (V : VariableChange K) :
    ∃ hns' : (V • W).toAffine.Nonsingular (variableChangeX V x) (variableChangeY V x y),
      addOrderOf (Point.some _ _ hns') = 3 := by
  obtain ⟨hy,ht,_⟩ := tangent_of_addOrderOf_three hns h3
  have hy' := variableChange_Y_ne (V := V) hy
  have hn : (V • W).toAffine.Nonsingular (variableChangeX V x) (variableChangeY V x y) := by
    apply (nonsingular_iff _ _).mpr
    exact ⟨variableChange_equation hns.1, Or.inr hy'⟩
  exact ⟨hn, addOrderOf_three_of_tangent hn hy' (variableChange_tangent hy ht)⟩

end
end VasiuICM.StandardModularFineLevelThreeScheme

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass
noncomputable section

private theorem residual_columns_det_ne (x y : ZMod 3 × ZMod 3)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hneg : x ≠ -y) :
    Matrix.det !![x.1,y.1;x.2,y.2] ≠ 0 := by
  have hfinite : ∀ a b c d : ZMod 3,
      (a,b) ≠ (0,0) → (c,d) ≠ (0,0) → (a,b) ≠ (c,d) →
      (a,b) ≠ (-c,-d) → a*d-b*c ≠ 0 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  simpa [Matrix.det_fin_two, mul_comm] using! hfinite x.1 x.2 y.1 y.2 hx hy hxy hneg

theorem exists_residualBasisChange_columns (x y : ZMod 3 × ZMod 3)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hneg : x ≠ -y) :
    ∃ g : ResidualLevelThreeBasis,
      residualBasisChange g (1,0) = x ∧ residualBasisChange g (0,1) = y := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![x.1,y.1;x.2,y.2]
    (residual_columns_det_ne x y hx hy hxy hneg)
  refine ⟨g, ?_, ?_⟩ <;>
    simp [residualBasisChange_apply, g, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem exists_residualPeriodPoint_basis (J : HodgeDomain)
    (P Q : periodThreeTorsion J)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : P ≠ Q) (hneg : P ≠ -Q) :
    ∃ g : ResidualLevelThreeBasis,
      residualPeriodPoint J g (1,0) = P.val ∧
      residualPeriodPoint J g (0,1) = Q.val := by
  let e := periodThreeTorsionEquiv J
  have hp : e.symm P ≠ 0 := fun h => hP (e.symm.injective (h.trans e.symm.map_zero.symm))
  have hq : e.symm Q ≠ 0 := fun h => hQ (e.symm.injective (h.trans e.symm.map_zero.symm))
  have hpq : e.symm P ≠ e.symm Q := fun h => hPQ (e.symm.injective h)
  have hn : e.symm P ≠ -e.symm Q := by
    rw [← map_neg]
    exact fun h => hneg (e.symm.injective h)
  obtain ⟨g,hg0,hg1⟩ := exists_residualBasisChange_columns _ _ hp hq hpq hn
  refine ⟨g, ?_, ?_⟩
  · change (e (residualBasisChange g (1,0))).val = P.val
    rw [hg0, e.apply_symm_apply]
  · change (e (residualBasisChange g (0,1))).val = Q.val
    rw [hg1, e.apply_symm_apply]

end
end VasiuICM.StandardModularPeriodUniformization

