import RequestProject.Vasiu.PeriodLatticeRigidity

/-! Literal witness-specific lattice equality. The invariant scaling proofs
are extracted from StandardModularPeriodJInvariant; the final calculation is
extracted from StandardModularLatticeJRigidity. No j-line, moduli quotient,
complex-point equivalence or supplied analytic comparison is imported.
-/
noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.PeriodLatticeVariableChangeWitness
open PeriodLatticeRigidity

theorem G_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) (n : ℕ) :
    L.G n = (s ^ n)⁻¹ * K.G n := by
  have hfwd : ∀ w : K.lattice, s * (w : ℂ) ∈ L.lattice := fun w => (hmem w).mp w.2
  have hbwd : ∀ l : L.lattice, s⁻¹ * (l : ℂ) ∈ K.lattice := by
    intro l
    refine (hmem _).mpr ?_
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    exact l.2
  let e : K.lattice ≃ L.lattice :=
    { toFun := fun w => ⟨s * (w : ℂ), hfwd w⟩
      invFun := fun l => ⟨s⁻¹ * (l : ℂ), hbwd l⟩
      left_inv := by
        intro w
        ext
        simp [← mul_assoc, inv_mul_cancel₀ hs]
      right_inv := by
        intro l
        ext
        simp [← mul_assoc, mul_inv_cancel₀ hs] }
  calc L.G n = ∑' l : L.lattice, ((l : ℂ) ^ n)⁻¹ := rfl
    _ = ∑' w : K.lattice, (((e w : L.lattice) : ℂ) ^ n)⁻¹ :=
        (e.tsum_eq (fun l : L.lattice => ((l : ℂ) ^ n)⁻¹)).symm
    _ = ∑' w : K.lattice, (s ^ n)⁻¹ * (((w : ℂ)) ^ n)⁻¹ := by
        refine tsum_congr fun w => ?_
        simp only [e, Equiv.coe_fn_mk, mul_pow, mul_inv, mul_comm]
    _ = (s ^ n)⁻¹ * K.G n := tsum_mul_left

theorem g₂_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    L.g₂ = (s ^ 4)⁻¹ * K.g₂ := by
  simp only [PeriodPair.g₂, G_of_homothety hs hmem 4]
  ring

theorem g₃_of_homothety {L K : PeriodPair} {s : ℂ} (hs : s ≠ 0)
    (hmem : ∀ w : ℂ, w ∈ K.lattice ↔ s * w ∈ L.lattice) :
    L.g₃ = (s ^ 6)⁻¹ * K.g₃ := by
  simp only [PeriodPair.g₃, G_of_homothety hs hmem 6]
  ring


theorem g₂_scalePair (s : ℂ) (hs : s ≠ 0) (K : PeriodPair) :
    (scalePair s hs K).g₂ = (s ^ 4)⁻¹ * K.g₂ :=
  g₂_of_homothety hs (fun w => mem_scalePair_iff s hs K w)

theorem g₃_scalePair (s : ℂ) (hs : s ≠ 0) (K : PeriodPair) :
    (scalePair s hs K).g₃ = (s ^ 6)⁻¹ * K.g₃ :=
  g₃_of_homothety hs (fun w => mem_scalePair_iff s hs K w)

/-- The scale is the inverse u-coordinate of the supplied variable change. -/
theorem lattice_eq_scalePair_of_variableChange {L K : PeriodPair}
    (C : WeierstrassCurve.VariableChange ℂ)
    (hC : C • (⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩ : WeierstrassCurve ℂ) =
      ⟨0, 0, 0, -K.g₂ / 4, -K.g₃ / 4⟩) :
    L.lattice = (scalePair ((C.u⁻¹ : ℂˣ) : ℂ)
      (Units.ne_zero (C.u⁻¹)) K).lattice := by
  set u : ℂ := ((C.u⁻¹ : ℂˣ) : ℂ) with hu
  have hune : u ≠ 0 := Units.ne_zero _
  have hC' : C • (⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩ : WeierstrassCurve ℂ) =
      ⟨0, 0, 0, -K.g₂ / 4, -K.g₃ / 4⟩ := hC
  obtain ⟨h₄, h₆⟩ := variableChange_short C (-L.g₂ / 4) (-L.g₃ / 4) (-K.g₂ / 4) (-K.g₃ / 4) hC'
  have h₂ : K.g₂ = u ^ 4 * L.g₂ := by linear_combination -4 * h₄
  have h₃ : K.g₃ = u ^ 6 * L.g₃ := by linear_combination -4 * h₆
  have hg₂ : L.g₂ = (scalePair u hune K).g₂ := by
    rw [g₂_scalePair, h₂, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hune), one_mul]
  have hg₃ : L.g₃ = (scalePair u hune K).g₃ := by
    rw [g₃_scalePair, h₃, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hune), one_mul]
  exact lattice_eq_of_invariants_eq L (scalePair u hune K) hg₂ hg₃


#print axioms G_of_homothety
#print axioms lattice_eq_scalePair_of_variableChange
end VasiuICM.PeriodLatticeVariableChangeWitness
