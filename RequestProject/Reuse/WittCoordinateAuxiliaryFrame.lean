import RequestProject.Reuse.WittCoordinateAuxiliaryDivided

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "J" => Ideal.span (Set.range (MvPowerSeries.X : Fin 2 → S))

theorem wittCoordinateIdeal_le_jacobson : J ≤ Ring.jacobson S := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  rw [AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.MvPowerSeries_isAdicComplete_maximalIdeal.M4cP4PS.maximalIdeal_eq_comap]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change MvPowerSeries.constantCoeff (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal (WittVector p k)
  rw [MvPowerSeries.constantCoeff_X]
  exact Ideal.zero_mem _

theorem wittCoordinateAuxiliary_prime_le_jacobson (n : ℕ) (hn : 1 ≤ n) :
    (Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))
      ⊔ Ideal.span {(p : S ⧸ J^(n+1))} ≤ Ring.jacobson (S ⧸ J^(n+1)) := by
  have h := wittCoordinateQuotient_relation_prime_le_jacobson p k (n+1)
  apply sup_le
  · apply sup_le
    · exact le_trans le_sup_left h
    · apply Ideal.map_le_iff_le_comap.mpr
      have hj : J^n ≤ Ring.jacobson S := le_trans (by simpa only [pow_one] using! (Ideal.pow_le_pow_right hn : J^n ≤ J^1)) (wittCoordinateIdeal_le_jacobson p k)
      exact le_trans hj (Ring.le_comap_jacobson (Ideal.Quotient.mk (J^(n+1))))
  · exact le_trans le_sup_right h

theorem wittCoordinateAuxiliaryDivided_span_range (n : ℕ) (hn : 1 ≤ n) :
    Submodule.span (S ⧸ J^(n+1)) (Set.range (wittCoordinateAuxiliaryDivided p k n hn)) = ⊤ := by
  have h1 : (1 : S ⧸ J^(n+1)) ∈ Submodule.span (S ⧸ J^(n+1)) (Set.range (wittCoordinateAuxiliaryDivided p k n hn)) := by
    apply Submodule.subset_span
    refine ⟨submoduleSupAddition _ _ _ _ (principalIdealGenerator _ (Ideal.Quotient.mk (J^(n+1)) E),0), ?_⟩
    rw [wittCoordinateAuxiliaryDivided_left]
    exact regularPrincipalDividedFrobenius_generator _ _ _ _
  apply top_unique
  intro a ha
  simpa only [smul_eq_mul,mul_one] using!
    (Submodule.span (S ⧸ J^(n+1)) (Set.range (wittCoordinateAuxiliaryDivided p k n hn))).smul_mem a h1

def wittCoordinateAuxiliaryFrameData (n : ℕ) (hn : 1 ≤ n) :
    FrobeniusFrameData p (S ⧸ J^(n+1))
      (Ideal.span {Ideal.Quotient.mk (J^(n+1)) E} ⊔ Ideal.map (Ideal.Quotient.mk (J^(n+1))) (J^n))
      (wittCoordinateQuotientFrobenius p k (n+1)) where
  divided := wittCoordinateAuxiliaryDivided p k n hn
  image_span := wittCoordinateAuxiliaryDivided_span_range p k n hn
  frobenius_mod := wittCoordinateQuotientFrobenius_mod_p p k (n+1)
  jacobson := wittCoordinateAuxiliary_prime_le_jacobson p k n hn

end VasiuICM
