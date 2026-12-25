import RequestProject.Vasiu.CMMainTheoremStatement
import RequestProject.Vasiu.PeriodSeriesHolomorphic

/-!
# The lattice `φ_J(q ℤ²)` is a rescaled period lattice `ℤ + ℤ z'`

For `q ∈ GL₂(ℚ)` let `ω_j = φ_J(q e_j)` and `J' = q⁻¹ J q`. Then `z_{J'} = ω₂ / ω₁`, the period
pair `(ω₁, ω₂)` is `ω₁ · (1, z_{J'})`, and `℘`, `℘'`, `g₂`, `g₃` of `φ_J(q ℤ²)` at `φ_J(q x)` are
`ω₁⁻²`, `ω₁⁻³`, `ω₁⁻⁴`, `ω₁⁻⁶` times the period-coordinate series at `x₀ + x₁ z_{J'}`.

The rescaling lemmas for `PeriodPair` follow TauCeti's
`TauCeti/Analysis/Complex/UpperHalfPlane/PeriodPair.lean` (Apache 2.0).
-/
noncomputable section
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction

/-- `c · (ω₁, ω₂)`. -/
def scalePair (c : ℂˣ) (L : PeriodPair) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    convert L.indep.map' (LinearMap.mulLeft ℝ (c : ℂ))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ c.ne_zero)) using 1
    ext i
    fin_cases i <;> rfl

theorem scalePair_lattice (c : ℂˣ) (L : PeriodPair) :
    (scalePair c L).lattice = L.lattice.map (LinearMap.mulLeft ℤ (c : ℂ)) := by
  simp [scalePair, PeriodPair.lattice, Submodule.map_span, Set.image_insert_eq]

/-- Multiplication by `c` from the lattice of `L` to that of `c L`. -/
def scaleEquiv (c : ℂˣ) (L : PeriodPair) : L.lattice ≃ₗ[ℤ] (scalePair c L).lattice :=
  (Submodule.equivMapOfInjective _ (mul_right_injective₀ c.ne_zero) L.lattice).trans
    (LinearEquiv.ofEq _ _ (scalePair_lattice c L).symm)

theorem coe_scaleEquiv (c : ℂˣ) (L : PeriodPair) (l : L.lattice) :
    (scaleEquiv c L l : ℂ) = c * l := by
  simp only [scaleEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact Submodule.coe_equivMapOfInjective_apply ..

theorem scalePair_G (c : ℂˣ) (L : PeriodPair) (n : ℕ) :
    (scalePair c L).G n = L.G n / (c : ℂ) ^ n := by
  rw [PeriodPair.G, PeriodPair.G, ← (scaleEquiv c L).toEquiv.tsum_eq, div_eq_mul_inv,
    ← tsum_mul_right]
  congr 1 with l
  simp [coe_scaleEquiv, mul_pow, mul_comm]

theorem scalePair_g₂ (c : ℂˣ) (L : PeriodPair) : (scalePair c L).g₂ = L.g₂ / (c : ℂ) ^ 4 := by
  rw [PeriodPair.g₂, PeriodPair.g₂, scalePair_G, mul_div_assoc]

theorem scalePair_g₃ (c : ℂˣ) (L : PeriodPair) : (scalePair c L).g₃ = L.g₃ / (c : ℂ) ^ 6 := by
  rw [PeriodPair.g₃, PeriodPair.g₃, scalePair_G, mul_div_assoc]

theorem scalePair_weierstrassP (c : ℂˣ) (L : PeriodPair) (z : ℂ) :
    (scalePair c L).weierstrassP (c * z) = L.weierstrassP z / (c : ℂ) ^ 2 := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (scaleEquiv c L).toEquiv.tsum_eq,
    div_eq_mul_inv, ← tsum_mul_right]
  congr 1 with l
  simp only [LinearEquiv.coe_toEquiv, coe_scaleEquiv, ← mul_sub, mul_pow, one_div, mul_inv]
  ring

theorem scalePair_derivWeierstrassP (c : ℂˣ) (L : PeriodPair) (z : ℂ) :
    (scalePair c L).derivWeierstrassP (c * z) = L.derivWeierstrassP z / (c : ℂ) ^ 3 := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (scaleEquiv c L).toEquiv.tsum_eq, neg_div, div_eq_mul_inv, ← tsum_mul_right]
  congr 2 with l
  simp only [LinearEquiv.coe_toEquiv, coe_scaleEquiv, ← mul_sub, mul_pow, div_eq_mul_inv,
    mul_inv]
  ring

theorem mem_scalePair_lattice (c : ℂˣ) (L : PeriodPair) (z : ℂ) :
    c * z ∈ (scalePair c L).lattice ↔ z ∈ L.lattice := by
  rw [scalePair_lattice, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ => mul_right_injective₀ c.ne_zero hyx ▸ hy, fun h => ⟨z, h, rfl⟩⟩

/-! ### The lattice `φ_J(q ℤ²)` -/

theorem hodgeVec_mulVec (J : HodgeDomain) (q : Matrix (Fin 2) (Fin 2) ℚ) (x : Fin 2 → ℚ) :
    hodgeVec J (q.mulVec x) = (x 0 : ℂ) * hodgeVec J (col q 0) + (x 1 : ℂ) * hodgeVec J (col q 1) := by
  simp only [hodgeVec, hodgeVecR, col, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  push_cast
  ring

theorem hodgeVec_col_ne_zero (J : HodgeDomain) (q : RationalMatrixGL2) (j : Fin 2) :
    hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) j) ≠ 0 := by
  have h := hodgeVec_col_linearIndependent J q
  fin_cases j
  · exact h.ne_zero 0
  · exact h.ne_zero 1

theorem period_conj_inv (J : HodgeDomain) (q : RationalMatrixGL2) :
    period (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J) =
      hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 1) /
        hodgeVec J (col (q : Matrix (Fin 2) (Fin 2) ℚ) 0) := by
  rw [period_rational_conjugation, map_inv, rationalToRealGL2_eq_map, MulEquiv.apply_symm_apply]
  set Q : Matrix (Fin 2) (Fin 2) ℚ := (q : Matrix (Fin 2) (Fin 2) ℚ)
  have hM : (((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) q)⁻¹ :
      Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (Q.map (algebraMap ℚ ℝ)).det⁻¹ •
        !![(Q 1 1 : ℝ), -(Q 0 1 : ℝ); -(Q 1 0 : ℝ), (Q 0 0 : ℝ)] := by
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.adjugate_fin_two,
      Ring.inverse_eq_inv]
    rfl
  have hdet : (Q.map (algebraMap ℚ ℝ)).det = ((Q.det : ℚ) : ℝ) := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
  have hdq : Q.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp q.isUnit |>.ne_zero
  have h0 := hodgeVec_col_ne_zero J q 0
  simp only [hodgeVec, hodgeVecR, col] at h0 ⊢
  rw [hM]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  have hD : (((Q.map (algebraMap ℚ ℝ)).det : ℝ) : ℂ) ≠ 0 := by
    rw [hdet]; exact_mod_cast hdq
  generalize ((Q.map (algebraMap ℚ ℝ)).det : ℝ) = D at hD ⊢
  push_cast
  field_simp
  ring

theorem periodPair_ext {L L' : PeriodPair} (h₁ : L.ω₁ = L'.ω₁) (h₂ : L.ω₂ = L'.ω₂) : L = L' := by
  cases L; cases L'; congr

/-- The conjugated Hodge point `q⁻¹ J q` of the factorization. -/
def conjPoint (J : HodgeDomain) (q : RationalMatrixGL2) : HodgeDomain :=
  rationalConjugateHodgePoint ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J

/-- `ω₁ = φ_J(q e₀)` as a unit. -/
def omegaUnit (J : HodgeDomain) (q : RationalMatrixGL2) : ℂˣ :=
  Units.mk0 _ (hodgeVec_col_ne_zero J q 0)

theorem hodgePair_eq_scale (J : HodgeDomain) (q : RationalMatrixGL2) :
    hodgePair J q = scalePair (omegaUnit J q)
      (PeriodSeries.pair (period (conjPoint J q)) (period_im_ne_zero _)) := by
  apply periodPair_ext
  · change _ = _ * 1; rw [mul_one]; rfl
  · change _ = _ * period (conjPoint J q)
    rw [conjPoint, period_conj_inv]
    simp only [omegaUnit, Units.val_mk0]
    rw [mul_div_cancel₀ _ (hodgeVec_col_ne_zero J q 0)]
    rfl

theorem hodgeVec_mulVec_eq_lin (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) :
    hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec x) =
      (omegaUnit J q : ℂ) * PeriodSeries.lin (period (conjPoint J q)) (x 0) (x 1) := by
  rw [hodgeVec_mulVec, conjPoint, period_conj_inv]
  simp only [omegaUnit, Units.val_mk0, PeriodSeries.lin]
  have h0 := hodgeVec_col_ne_zero J q 0
  push_cast
  field_simp

theorem hodgePair_weierstrassP (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) :
    (hodgePair J q).weierstrassP (hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec x)) =
      PeriodSeries.wp (x 0) (x 1) (period (conjPoint J q)) / (omegaUnit J q : ℂ) ^ 2 := by
  rw [hodgePair_eq_scale, hodgeVec_mulVec_eq_lin, scalePair_weierstrassP,
    PeriodSeries.pair_weierstrassP]

theorem hodgePair_derivWeierstrassP (J : HodgeDomain) (q : RationalMatrixGL2) (x : Fin 2 → ℚ) :
    (hodgePair J q).derivWeierstrassP (hodgeVec J ((q : Matrix (Fin 2) (Fin 2) ℚ).mulVec x)) =
      PeriodSeries.wp' (x 0) (x 1) (period (conjPoint J q)) / (omegaUnit J q : ℂ) ^ 3 := by
  rw [hodgePair_eq_scale, hodgeVec_mulVec_eq_lin, scalePair_derivWeierstrassP,
    PeriodSeries.pair_derivWeierstrassP]

theorem hodgePair_g₂ (J : HodgeDomain) (q : RationalMatrixGL2) :
    (hodgePair J q).g₂ = PeriodSeries.g₂ (period (conjPoint J q)) / (omegaUnit J q : ℂ) ^ 4 := by
  rw [hodgePair_eq_scale, scalePair_g₂, PeriodSeries.pair_g₂]

theorem hodgePair_g₃ (J : HodgeDomain) (q : RationalMatrixGL2) :
    (hodgePair J q).g₃ = PeriodSeries.g₃ (period (conjPoint J q)) / (omegaUnit J q : ℂ) ^ 6 := by
  rw [hodgePair_eq_scale, scalePair_g₃, PeriodSeries.pair_g₃]

end VasiuICM.CanonicalShimuraModel
