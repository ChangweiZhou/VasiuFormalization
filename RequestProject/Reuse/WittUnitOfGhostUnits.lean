import RequestProject.Reuse.WittInverseFinitePrefixes

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittUnit_of_ghost_units (hp : IsRegular (p : A)) (w : WittVector p A)
    (hu : ∀ n, IsUnit (WittVector.ghostComponent n w)) : IsUnit w := by
  classical
  choose x hx using wittInverse_finite_prefix p A hp w hu
  let y : WittVector p A := WittVector.mk p (fun n => (x (n+1)).coeff n)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨y, ?_⟩
  apply WittVector.ext
  intro n
  have he : (w*y).coeff n = (w * x (n+1)).coeff n := by
    apply wittMul_coeff_eq_of_right_prefix p A hp
    intro i hi
    change (x (i+1)).coeff i = (x (n+1)).coeff i
    apply wittInverse_prefix_unique p A hp w _ _ hu i
    · intro j hj
      exact hx (i+1) j (Nat.lt_succ_of_le hj)
    · intro j hj
      exact hx (n+1) j (Nat.lt_succ_of_le (hj.trans hi))
  exact he.trans (hx (n+1) n (Nat.lt_succ_self n))

theorem wittUnit_iff_ghost_units (hp : IsRegular (p : A)) (w : WittVector p A) :
    IsUnit w ↔ ∀ n, IsUnit (WittVector.ghostComponent n w) := by
  constructor
  · intro h n
    exact h.map (WittVector.ghostComponent n)
  · exact wittUnit_of_ghost_units p A hp w

end VasiuICM
