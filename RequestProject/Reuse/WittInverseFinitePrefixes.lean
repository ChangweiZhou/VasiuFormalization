import RequestProject.Reuse.WittProductCoordinateAdjustment

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittInverse_finite_prefix (hp : IsRegular (p : A)) (w : WittVector p A)
    (hu : ∀ n, IsUnit (WittVector.ghostComponent n w)) (n : ℕ) :
    ∃ x : WittVector p A, ∀ i < n, (w*x).coeff i = (1 : WittVector p A).coeff i := by
  induction n with
  | zero => exact ⟨0, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨u, hu⟩ := hu n
    let d : A := ↑u⁻¹ * ((1 : WittVector p A).coeff n - (w*x).coeff n)
    refine ⟨wittCoordinateAdjust p A x n d, ?_⟩
    intro i hi
    by_cases he : i = n
    · subst i
      rw [wittProductCoordinateAdjustment p A hp, ← hu]
      dsimp [d]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      exact add_sub_cancel _ _
    · have hin : i < n := by omega
      rw [wittMul_coeff_eq_of_right_prefix p A hp w
        (wittCoordinateAdjust p A x n d) x i
        (fun j hj => wittCoordinateAdjust_below p A x n d j (lt_of_le_of_lt hj hin))]
      exact hx i hin

theorem wittInverse_prefix_unique (hp : IsRegular (p : A)) (w x y : WittVector p A)
    (hu : ∀ n, IsUnit (WittVector.ghostComponent n w)) (n : ℕ)
    (hx : ∀ i ≤ n, (w*x).coeff i = (1 : WittVector p A).coeff i)
    (hy : ∀ i ≤ n, (w*y).coeff i = (1 : WittVector p A).coeff i) :
    x.coeff n = y.coeff n := by
  apply wittCoeff_eq_of_ghost_prefix p A hp
  intro i hi
  have he := wittGhost_eq_of_coeff_prefix p A (w*x) (w*y) i
    (fun j hj => (hx j (hj.trans hi)).trans (hy j (hj.trans hi)).symm)
  rw [map_mul, map_mul] at he
  exact (hu i).mul_left_cancel he

end VasiuICM
