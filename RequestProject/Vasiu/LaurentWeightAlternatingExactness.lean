import RequestProject.Vasiu.LaurentWeightAlternatingCochains

/-! The actual alternating weight differential squares to zero. Every
mixed-sign Laurent weight is contracted inside its support submodule;
all statements hold over arbitrary commutative coefficient rings. -/
noncomputable section
universe u
namespace VasiuICM
variable {R : Type u} [CommRing R] {N : ℕ}

theorem alternatingCechDifferential_sq {m : ℕ}
    (c : LaurentAlternatingCochain R N m) :
    alternatingCechDifferential (alternatingCechDifferential c) = 0 := by
  let lam := coordinateSumLinear R N
  let f := lam.smulRight (lam.smulRight c)
  have hf : ∀ x y, f x y = f y x := by
    intro x y
    simp only [f, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_smul]
    rw [mul_comm]
  have he : AlternatingMap.alternatizeUncurryFinLM.comp f =
      lam.smulRight (alternatingCechDifferential c) := by
    apply LinearMap.ext
    intro x
    simp [f, lam, alternatingCechDifferential]
  change AlternatingMap.alternatizeUncurryFin
    (lam.smulRight (alternatingCechDifferential c)) = 0
  rw [← he]
  exact AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric hf

theorem alternatingCechDifferential_supported {m : ℕ} {e : Fin N → ℤ}
    {c : LaurentAlternatingCochain R N m}
    (hc : LaurentWeightSupported e (alternatingTupleEval c)) :
    LaurentWeightSupported e (alternatingTupleEval (alternatingCechDifferential c)) := by
  rw [alternatingTupleEval_differential]
  exact hc.differential

theorem alternatingCechInsert_supported {m : ℕ} {e : Fin N → ℤ}
    {c : LaurentAlternatingCochain R N (m + 1)}
    (hc : LaurentWeightSupported e (alternatingTupleEval c))
    (k : Fin N) (hk : 0 ≤ e k) :
    LaurentWeightSupported e (alternatingTupleEval (alternatingCechInsert k c)) := by
  rw [alternatingTupleEval_insert]
  exact hc.insert k hk

theorem alternating_weight_cocycle_is_boundary {m : ℕ} {e : Fin N → ℤ}
    (k : Fin N) (hk : 0 ≤ e k) (c : LaurentAlternatingCochain R N (m + 1))
    (hc : LaurentWeightSupported e (alternatingTupleEval c))
    (hz : alternatingCechDifferential c = 0) :
    ∃ b : LaurentAlternatingCochain R N m,
      LaurentWeightSupported e (alternatingTupleEval b) ∧
      alternatingCechDifferential b = c := by
  refine ⟨alternatingCechInsert k c,alternatingCechInsert_supported hc k hk,?_⟩
  have h := alternatingCech_insert_differential k c
  rw [hz] at h
  simpa [alternatingCechInsert] using! h

theorem alternating_negative_weight_augmentation_zero {e : Fin N → ℤ}
    (hne : ∃ i, e i < 0) (c : LaurentAlternatingCochain R N 0)
    (hc : LaurentWeightSupported e (alternatingTupleEval c)) : c = 0 := by
  apply alternatingTupleEval_injective
  funext v
  exact hc.augmentation_zero hne v

end VasiuICM
#print axioms VasiuICM.alternatingCechDifferential_sq
#print axioms VasiuICM.alternating_weight_cocycle_is_boundary
#print axioms VasiuICM.alternating_negative_weight_augmentation_zero
