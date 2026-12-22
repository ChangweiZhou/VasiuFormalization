import RequestProject.Vasiu.AwayFullLocalCorrection

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Literal-away scalar normalization for the positive prime-to-p rational
ratios used by the ORIGINAL normal form. Neither a nor b is discarded. -/
noncomputable section
namespace VasiuICM
open IsDedekindDomain StandardModularFullLevelReduction

theorem exists_awayFullScalarCorrection (p : ℕ) (hp : p.Prime)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hap : Nat.Coprime a p) (hbp : Nat.Coprime b p)
    (r : ℚˣ) (hr : r.val = (a:ℚ)/(b:ℚ)) :
    ∃ u : generalLinearTwoMatrixIntegralSubgroup,
      fullIntegralAwayMatrixRestriction p hp u = 1 ∧
      awayMatrixFullLift p hp
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (Matrix.GeneralLinearGroup.scalar (Fin 2) r)) =
        rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r)*u.val := by
  apply exists_awayFullLocalCorrection p hp
    (rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) r))
  intro v hv
  have hA := finiteMatrixIntegralAt_positiveDiagonal p a hp ha hap v hv
  have hB := finiteMatrixIntegralAt_positiveDiagonal p b hp hb hbp v hv
  have ha0 := hA.1 1 1
  have hai := hA.2 1 1
  have hb0 := hB.1 1 1
  have hbi := hB.2 1 1
  change algebraMap ℚ (v.adicCompletion ℚ) (a:ℚ) ∈ _ at ha0
  change algebraMap ℚ (v.adicCompletion ℚ) ((a:ℚ)⁻¹) ∈ _ at hai
  change algebraMap ℚ (v.adicCompletion ℚ) (b:ℚ) ∈ _ at hb0
  change algebraMap ℚ (v.adicCompletion ℚ) ((b:ℚ)⁻¹) ∈ _ at hbi
  have hab : algebraMap ℚ (v.adicCompletion ℚ) ((a:ℚ)/(b:ℚ)) ∈
      v.adicCompletionIntegers ℚ := by
    rw [div_eq_mul_inv,map_mul]
    exact (v.adicCompletionIntegers ℚ).mul_mem _ _ ha0 hbi
  have hba : algebraMap ℚ (v.adicCompletion ℚ) ((b:ℚ)/(a:ℚ)) ∈
      v.adicCompletionIntegers ℚ := by
    rw [div_eq_mul_inv,map_mul]
    exact (v.adicCompletionIntegers ℚ).mul_mem _ _ hb0 hai
  have hrinv : (r⁻¹).val = (b:ℚ)/(a:ℚ) := by
    rw [Units.val_inv_eq_inv_val,hr,inv_div]
  have hm (s : ℚˣ) (hs : algebraMap ℚ (v.adicCompletion ℚ) s.val ∈
      v.adicCompletionIntegers ℚ) :
      ∀ i j, ((rationalMatrixToFiniteAdeles (Matrix.GeneralLinearGroup.scalar (Fin 2) s)) i j) v ∈
        v.adicCompletionIntegers ℚ := by
    intro i j
    change algebraMap ℚ (v.adicCompletion ℚ) (if i=j then s.val else 0) ∈ _
    split_ifs
    · exact hs
    · simpa only [map_zero] using! (v.adicCompletionIntegers ℚ).zero_mem
  constructor
  · exact hm r (by rw [hr]; exact hab)
  · rw [←map_inv,←map_inv]
    exact hm r⁻¹ (by rw [hrinv]; exact hba)

end VasiuICM
#print axioms VasiuICM.exists_awayFullScalarCorrection
