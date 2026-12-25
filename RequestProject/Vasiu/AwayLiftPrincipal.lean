import RequestProject.Vasiu.AwayMatrixFullLift
import RequestProject.Vasiu.AwayIntegralMatrixResidueKernel
import RequestProject.Vasiu.FullIntegralAwayPrincipalRestriction

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-! The full lift (identity at `p`) of an away principal-level matrix lies in the full
principal level. -/
noncomputable section
open IsDedekindDomain
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness

variable (p : ℕ) (hp : p.Prime)

theorem awayMatrixFullLift_at_away
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp))
    (v : HeightOneSpectrum ℤ) (hv : v.asIdeal ≠ Ideal.span {(p:ℤ)}) (i j : Fin 2) :
    ((awayMatrixFullLift p hp g) i j) v = (g i j) ⟨v, hv⟩ := by
  have h := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp) =>
    ((M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp)) i j) ⟨v, hv⟩) (awayMatrixFullLift_restrict p hp g)
  exact h

theorem fa_mul_apply (x y : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    (x * y) v = x v * y v := rfl
theorem fa_sub_apply (x y : RationalFiniteAdeleRing) (v : HeightOneSpectrum ℤ) :
    (x - y) v = x v - y v := rfl
theorem fa_ite_apply (i j : Fin 2) (v : HeightOneSpectrum ℤ) :
    (if i = j then (1 : RationalFiniteAdeleRing) else 0) v = if i = j then 1 else 0 := by
  split_ifs <;> rfl
theorem aw_mul_apply (x y : RationalAwayFromPAdeleRing p hp) (w : RationalAwayFromPPlaces p) :
    (x * y) w = x w * y w := rfl
theorem aw_sub_apply (x y : RationalAwayFromPAdeleRing p hp) (w : RationalAwayFromPPlaces p) :
    (x - y) w = x w - y w := rfl
theorem aw_ite_apply (i j : Fin 2) (w : RationalAwayFromPPlaces p) :
    (if i = j then (1 : RationalAwayFromPAdeleRing p hp) else 0) w = if i = j then 1 else 0 := by
  split_ifs <;> rfl
theorem aw_natCast_apply (N : ℕ) (w : RationalAwayFromPPlaces p) :
    (N : RationalAwayFromPAdeleRing p hp) w = algebraMap ℚ (w.val.adicCompletion ℚ) (N : ℚ) := by
  simp only [map_natCast]; rfl
theorem fa_algebraMap_apply (r : ℚ) (v : HeightOneSpectrum ℤ) :
    (algebraMap ℚ RationalFiniteAdeleRing r) v = algebraMap ℚ (v.adicCompletion ℚ) r := rfl

theorem awayMatrixFullLift_entry_integral
    (g : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPAdeleRing p hp))
    (hg : ∀ i j, (g i j) ∈ rationalAwayFromPIntegralSet p hp) (i j : Fin 2) :
    (awayMatrixFullLift p hp g) i j ∈ rationalFiniteAdeleIntegralSet := by
  apply (RationalFiniteAdeleIntegralSet.mem_iff _).mpr
  intro v
  by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
  · rw [awayMatrixFullLift_at_p p hp g v hv]
    split_ifs
    · exact (v.adicCompletionIntegers ℚ).one_mem
    · exact (v.adicCompletionIntegers ℚ).zero_mem
  · rw [awayMatrixFullLift_at_away p hp g v hv]
    exact (RationalAwayFromPIntegralSet.mem_iff _).mp (hg i j) ⟨v, hv⟩

theorem awayMatrixFullLift_mem_principal (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hk : awayIntegralMatrixResidue p hp N hN hNp k = 1) :
    awayMatrixFullLift p hp k.val ∈ generalLinearTwoMatrixPrincipalLevel N := by
  have hcong := (awayIntegralMatrixResidue_eq_one_iff p hp N hN hNp k).mp hk
  refine ⟨⟨awayMatrixFullLift_entry_integral p hp k.val k.property.1, ?_⟩, ?_⟩
  · rw [← map_inv]
    exact awayMatrixFullLift_entry_integral p hp k.val⁻¹ k.property.2
  intro i j
  obtain ⟨b, hb, hbe⟩ := hcong i j
  let c : RationalFiniteAdeleRing := algebraMap ℚ RationalFiniteAdeleRing ((N : ℚ)⁻¹)
  refine ⟨c * ((awayMatrixFullLift p hp k.val) i j - if i = j then 1 else 0), ?_, ?_⟩
  · apply (RationalFiniteAdeleIntegralSet.mem_iff _).mpr
    intro v
    rw [fa_mul_apply, fa_sub_apply, fa_ite_apply]
    by_cases hv : v.asIdeal = Ideal.span {(p:ℤ)}
    · rw [awayMatrixFullLift_at_p p hp k.val v hv, sub_self, mul_zero]
      exact (v.adicCompletionIntegers ℚ).zero_mem
    · have hbv := (RationalAwayFromPIntegralSet.mem_iff _).mp hb ⟨v, hv⟩
      have hbe' := congrArg (fun x : RationalAwayFromPAdeleRing p hp => x ⟨v, hv⟩) hbe
      simp only [aw_sub_apply, aw_ite_apply, aw_mul_apply, aw_natCast_apply] at hbe'
      rw [awayMatrixFullLift_at_away p hp k.val v hv, hbe', fa_algebraMap_apply, ← mul_assoc,
        ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), map_one, one_mul]
      exact hbv
  · rw [← mul_assoc]
    have : (N : RationalFiniteAdeleRing) * c = 1 := by
      rw [show (N : RationalFiniteAdeleRing) = algebraMap ℚ RationalFiniteAdeleRing (N : ℚ) by
        simp only [map_natCast], ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN), map_one]
    rw [this, one_mul]

end VasiuICM
#print axioms VasiuICM.awayMatrixFullLift_mem_principal
