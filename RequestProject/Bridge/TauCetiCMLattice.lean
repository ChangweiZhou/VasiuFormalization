import RequestProject.Vasiu.CMLatticeIdeal
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli

/-! # Bridge to TauCeti: the `j`-invariant of a CM lattice is an algebraic integer

For a CM point `P` and `G ∈ GL₂(𝔸_f)`, the lattice `φ_J(G Ẑ² ∩ ℚ²)` of `CMMainTheorem` is
`φ_J(v₀) · ι(𝔞_G)` (`mem_latticePair_iff_ideal`), so every period ratio of it lies in `ι(E)` and
satisfies an integral quadratic equation. TauCeti's `isIntegral_j_of_quadratic` then shows that
`j` of the lattice is an algebraic integer. This is the algebraicity input of CM-4a.
-/

noncomputable section

namespace VasiuICM.CanonicalShimuraModel

open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
open TensorProduct

lemma exists_int_eq_mul_of_den_dvd (q : ℚ) {m : ℕ} (h : q.den ∣ m) : ∃ z : ℤ, (z : ℚ) = q * m := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨q.num * k, ?_⟩
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-- An element of the imaginary quadratic field whose image is not real satisfies an integral
quadratic equation with nonzero leading coefficient. -/
theorem exists_int_quadratic_of_embedding (P : ModularCMPoint) (e : P.E)
    (he : (P.embedding e).im ≠ 0) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * P.embedding e ^ 2 + b * P.embedding e + c = 0 := by
  have hint : IsIntegral ℚ e := Algebra.IsIntegral.isIntegral e
  have hnot : e ∉ (algebraMap ℚ P.E).range := by
    rintro ⟨q, rfl⟩
    apply he
    rw [eq_ratCast, map_ratCast]
    exact Complex.ratCast_im q
  have hle : (minpoly ℚ e).natDegree ≤ 2 := by
    have := minpoly.natDegree_le (A := ℚ) e
    rwa [P.finrank_eq] at this
  have hne1 : (minpoly ℚ e).natDegree ≠ 1 := by
    intro h1
    exact hnot (minpoly.natDegree_eq_one_iff.mp h1)
  have hpos : 0 < (minpoly ℚ e).natDegree := minpoly.natDegree_pos hint
  have h2 : (minpoly ℚ e).natDegree = 2 := by omega
  have hmonic : (minpoly ℚ e).coeff 2 = 1 := by
    have := (minpoly.monic hint).leadingCoeff
    rwa [Polynomial.leadingCoeff, h2] at this
  set c0 := (minpoly ℚ e).coeff 0
  set c1 := (minpoly ℚ e).coeff 1
  have hrel : (c0 : ℂ) + c1 * P.embedding e + P.embedding e ^ 2 = 0 := by
    have h := minpoly.aeval ℚ e
    rw [Polynomial.aeval_eq_sum_range, h2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hmonic] at h
    have h' := congrArg P.embedding h
    simp only [map_add, map_zero, map_mul, map_pow, Algebra.smul_def, pow_zero, pow_one,
      mul_one, one_mul, map_one, eq_ratCast, map_ratCast] at h'
    linear_combination h'
  set n : ℕ := c0.den * c1.den
  obtain ⟨z0, hz0⟩ := exists_int_eq_mul_of_den_dvd c0 (m := n) (dvd_mul_right _ _)
  obtain ⟨z1, hz1⟩ := exists_int_eq_mul_of_den_dvd c1 (m := n) (dvd_mul_left _ _)
  have hn : (n : ℤ) ≠ 0 := by
    have : n ≠ 0 := Nat.mul_ne_zero c0.den_ne_zero c1.den_ne_zero
    exact_mod_cast this
  refine ⟨n, z1, z0, hn, ?_⟩
  have hz0' : (z0 : ℂ) = (c0 : ℂ) * n := by exact_mod_cast hz0
  have hz1' : (z1 : ℂ) = (c1 : ℂ) * n := by exact_mod_cast hz1
  rw [hz0', hz1']
  push_cast
  linear_combination (n : ℂ) * hrel

/-- Every ratio of two nonzero points of the lattice of `G` lies in `ι(E)`. -/
theorem exists_embedding_eq_div_of_mem_latticePair (P : ModularCMPoint) (G : FiniteAdeleMatrixGL2)
    {z w : ℂ} (hz : z ∈ (latticePair P.J G).lattice) (hw : w ∈ (latticePair P.J G).lattice)
    (hw0 : w ≠ 0) : ∃ e : P.E, P.embedding e = z / w := by
  have hv : (![1, 0] : Fin 2 → ℚ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  obtain ⟨a, -, rfl⟩ := (mem_latticePair_iff_ideal P hv G z).mp hz
  obtain ⟨b, -, rfl⟩ := (mem_latticePair_iff_ideal P hv G w).mp hw
  have hb : P.embedding b ≠ 0 := fun h => hw0 (by rw [h, zero_mul])
  have hv0 : hodgeVec P.J ![1, 0] ≠ 0 := fun h => hw0 (by rw [h, mul_zero])
  refine ⟨a / b, ?_⟩
  rw [map_div₀]
  field_simp

/-- **The `j`-invariant of a CM lattice is an algebraic integer.** -/
theorem isIntegral_j_latticePair (P : ModularCMPoint) (G : FiniteAdeleMatrixGL2) :
    IsIntegral ℤ (latticePair P.J G).weierstrassCurve.j := by
  obtain ⟨c, τ, h⟩ := (latticePair P.J G).exists_lattice_eq_smul_periodPair
  have h1 : (c : ℂ) * τ ∈ (latticePair P.J G).lattice := by
    rw [h]
    exact (c • τ.periodPair).ω₁_mem_lattice
  have h2 : (c : ℂ) * 1 ∈ (latticePair P.J G).lattice := by
    rw [h]
    exact (c • τ.periodPair).ω₂_mem_lattice
  have hc : (c : ℂ) * 1 ≠ 0 := by simp
  obtain ⟨e, he⟩ := exists_embedding_eq_div_of_mem_latticePair P G h1 h2 hc
  have hτ : P.embedding e = τ := by
    rw [he]
    field_simp
  have him : (P.embedding e).im ≠ 0 := by
    rw [hτ]
    exact τ.im_pos.ne'
  obtain ⟨a, b, c', ha, hq⟩ := exists_int_quadratic_of_embedding P e him
  rw [hτ] at hq
  rw [PeriodPair.weierstrassCurve_j_eq_of_lattice_eq_smul h,
    UpperHalfPlane.weierstrassCurve_j_periodPair]
  exact TauCeti.ModularForm.isIntegral_j_of_quadratic ha hq


/-- **A model over `ℚ(j)`.** Every lattice is homothetic to one whose invariants `g₂, g₃` lie in
`ℚ(j)`: for `j ≠ 0, 1728` both become `27 j / (j - 1728)`, and for `j = 0` (resp. `1728`) the
nonzero invariant becomes `1`. -/
theorem exists_smul_g₂_g₃_mem_adjoin_j (L : PeriodPair) :
    ∃ c : ℂˣ, (c • L).g₂ ∈ IntermediateField.adjoin ℚ {L.weierstrassCurve.j} ∧
      (c • L).g₃ ∈ IntermediateField.adjoin ℚ {L.weierstrassCurve.j} := by
  set F := IntermediateField.adjoin ℚ {L.weierstrassCurve.j}
  have hjF : L.weierstrassCurve.j ∈ F := IntermediateField.mem_adjoin_simple_self ℚ _
  have hΔ0 : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [← PeriodPair.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_ne_zero
  by_cases h2 : L.g₂ = 0
  · have h3 : L.g₃ ≠ 0 := fun h3 => hΔ0 (by rw [h2, h3]; ring)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq L.g₃ (by norm_num : 0 < 6)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h3 (by rw [← hc]; ring)
    refine ⟨Units.mk0 c hc0, ?_, ?_⟩
    · rw [PeriodPair.g₂_smul, h2, zero_div]
      exact F.zero_mem
    · rw [PeriodPair.g₃_smul, Units.val_mk0, hc, div_self h3]
      exact F.one_mem
  by_cases h3 : L.g₃ = 0
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq L.g₂ (by norm_num : 0 < 4)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h2 (by rw [← hc]; ring)
    refine ⟨Units.mk0 c hc0, ?_, ?_⟩
    · rw [PeriodPair.g₂_smul, Units.val_mk0, hc, div_self h2]
      exact F.one_mem
    · rw [PeriodPair.g₃_smul, h3, zero_div]
      exact F.zero_mem
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (L.g₃ / L.g₂) (by norm_num : 0 < 2)
    have hq0 : L.g₃ / L.g₂ ≠ 0 := div_ne_zero h3 h2
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hq0 (by rw [← hc]; ring)
    have hj : L.weierstrassCurve.j = 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) :=
      PeriodPair.weierstrassCurve_j L
    have hΔ0' : L.g₂ ^ 3 - L.g₃ ^ 2 * 27 ≠ 0 := by
      rw [mul_comm]
      exact hΔ0
    have e1 : L.weierstrassCurve.j - 1728 =
        46656 * L.g₃ ^ 2 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
      rw [hj, eq_div_iff hΔ0, sub_mul, div_mul_cancel₀ _ hΔ0]
      ring
    have hj1728 : L.weierstrassCurve.j - 1728 ≠ 0 := by
      rw [e1]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h3)) hΔ0
    have hval : L.g₂ ^ 3 / L.g₃ ^ 2 =
        27 * L.weierstrassCurve.j / (L.weierstrassCurve.j - 1728) := by
      rw [eq_div_iff hj1728, e1, hj]
      field_simp
      ring
    have hmem : L.g₂ ^ 3 / L.g₃ ^ 2 ∈ F := by
      rw [hval]
      exact F.div_mem (F.mul_mem (F.algebraMap_mem 27) hjF)
        (F.sub_mem hjF (F.algebraMap_mem 1728))
    refine ⟨Units.mk0 c hc0, ?_, ?_⟩
    · rw [PeriodPair.g₂_smul, Units.val_mk0]
      have : L.g₂ / c ^ 4 = L.g₂ ^ 3 / L.g₃ ^ 2 := by
        rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
        field_simp
      rw [this]
      exact hmem
    · rw [PeriodPair.g₃_smul, Units.val_mk0]
      have : L.g₃ / c ^ 6 = L.g₂ ^ 3 / L.g₃ ^ 2 := by
        rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, hc]
        field_simp
      rw [this]
      exact hmem


/-- **CM-4b.** The lattice of a CM point is homothetic to one whose invariants lie in the number
field `ℚ(j)`. -/
theorem exists_numberField_model_latticePair (P : ModularCMPoint) (G : FiniteAdeleMatrixGL2) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(latticePair P.J G).weierstrassCurve.j}) ∧
      ∃ c : ℂˣ,
        (c • latticePair P.J G).g₂ ∈
          IntermediateField.adjoin ℚ {(latticePair P.J G).weierstrassCurve.j} ∧
        (c • latticePair P.J G).g₃ ∈
          IntermediateField.adjoin ℚ {(latticePair P.J G).weierstrassCurve.j} := by
  have hint : IsIntegral ℚ (latticePair P.J G).weierstrassCurve.j :=
    (isIntegral_j_latticePair P G).tower_top
  exact ⟨IntermediateField.adjoin.finiteDimensional hint,
    exists_smul_g₂_g₃_mem_adjoin_j (latticePair P.J G)⟩

end VasiuICM.CanonicalShimuraModel
