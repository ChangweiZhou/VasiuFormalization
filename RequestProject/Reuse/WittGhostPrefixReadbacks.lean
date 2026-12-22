import RequestProject.Reuse.WittGhostPrefixUnique

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]

theorem wittGhost_eq_of_coeff_prefix (x y : WittVector p A) (n : ℕ)
    (h : ∀ i ≤ n, x.coeff i = y.coeff i) :
    WittVector.ghostComponent n x = WittVector.ghostComponent n y := by
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem wittCoeff_eq_of_ghost_prefix (hp : IsRegular (p : A))
    (x y : WittVector p A) (n : ℕ)
    (h : ∀ i ≤ n, WittVector.ghostComponent i x = WittVector.ghostComponent i y) :
    x.coeff n = y.coeff n := by
  apply wittGhost_prefix_unique p A hp x.coeff y.coeff n
  intro i hi
  simpa only [WittVector.ghostComponent_apply, aeval_wittPolynomial] using! h i hi

theorem wittMul_coeff_eq_of_right_prefix (hp : IsRegular (p : A))
    (w x y : WittVector p A) (n : ℕ) (h : ∀ i ≤ n, x.coeff i = y.coeff i) :
    (w*x).coeff n = (w*y).coeff n := by
  apply wittCoeff_eq_of_ghost_prefix p A hp
  intro i hi
  rw [map_mul, map_mul, wittGhost_eq_of_coeff_prefix p A x y i
    (fun j hj => h j (hj.trans hi))]

end VasiuICM
