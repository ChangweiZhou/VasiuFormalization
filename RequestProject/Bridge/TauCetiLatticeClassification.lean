import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification

/-! # Bridge to TauCeti: lattices up to homothety (CM-5a of the plan for `CMMainTheorem`)

TauCeti proves the uniformization theorem (`PeriodPair.exists_g₂_g₃_eq`) and that the
`j`-invariant classifies lattices up to homothety (`PeriodPair.weierstrassCurve_j_eq_iff`).
Together they show that, for a field automorphism `σ` of `ℂ` (continuous or not), the pair
`(σ g₂(Λ), σ g₃(Λ))` is `(c⁴ g₂(Λ'), c⁶ g₃(Λ'))` for some `c ≠ 0` as soon as `σ j(Λ) = j(Λ')`.
So the two invariant equations of `CMMainTheorem` follow from the `j`-equation alone.
-/

namespace VasiuICM.TauCetiBridge

/-- **CM-5a.** If `σ j(Λ) = j(Λ')` then `σ g₂(Λ) = c⁴ g₂(Λ')` and `σ g₃(Λ) = c⁶ g₃(Λ')` for some
`c ≠ 0`. Here `j(Λ) = 1728 g₂³ / (g₂³ - 27 g₃²)`. -/
theorem exists_scale_of_map_j_eq {L L' : PeriodPair} (σ : ℂ →+* ℂ)
    (hj : σ (1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)) =
      1728 * L'.g₂ ^ 3 / (L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2)) :
    ∃ c : ℂ, c ≠ 0 ∧ σ L.g₂ = c ^ 4 * L'.g₂ ∧ σ L.g₃ = c ^ 6 * L'.g₃ := by
  have hΔ0 : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [← PeriodPair.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_ne_zero
  have hΔ : (σ L.g₂) ^ 3 - 27 * (σ L.g₃) ^ 2 ≠ 0 := by
    have h : σ (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ≠ 0 := (map_ne_zero σ).mpr hΔ0
    simpa [map_sub, map_mul, map_pow, map_ofNat] using h
  obtain ⟨M, hM2, hM3⟩ := PeriodPair.exists_g₂_g₃_eq hΔ
  have hjM : M.weierstrassCurve.j = L'.weierstrassCurve.j := by
    rw [PeriodPair.weierstrassCurve_j, PeriodPair.weierstrassCurve_j, hM2, hM3, ← hj]
    simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
  obtain ⟨c, hc⟩ := PeriodPair.homothetic_def.mp (PeriodPair.weierstrassCurve_j_eq_iff.mp hjM)
  obtain ⟨h2, h3⟩ := PeriodPair.g₂_eq_and_g₃_eq_of_lattice_eq hc
  rw [PeriodPair.g₂_smul] at h2
  rw [PeriodPair.g₃_smul] at h3
  have hc0 : (c : ℂ) ≠ 0 := c.ne_zero
  refine ⟨c, hc0, ?_, ?_⟩
  · rw [← hM2, h2]
    field_simp
  · rw [← hM3, h3]
    field_simp

end VasiuICM.TauCetiBridge
