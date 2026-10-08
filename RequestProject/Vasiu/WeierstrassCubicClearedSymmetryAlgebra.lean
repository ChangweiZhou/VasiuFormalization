import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities

/-! # Symmetry identities for the actual cleared addition polynomial

These ring identities are intended for the opposite mixed input chart and
commutativity comparison. They do not assert a global scheme group law.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
variable {R : Type*} [CommRing R]

theorem clearedAdditionPolynomialTriple_map {S : Type*} [CommRing S]
    (f : R →+* S) (a₁ a₂ a₃ x₁ x₂ y₁ d q : R) (i : Fin 3) :
    f (clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q i) =
      clearedAdditionPolynomialTriple (f a₁) (f a₂) (f a₃)
        (f x₁) (f x₂) (f y₁) (f d) (f q) i := by
  fin_cases i <;> dsimp [clearedAdditionPolynomialTriple] <;>
    simp only [map_mul, map_add, map_sub, map_neg, map_pow]

theorem clearedSlope_shift_cross (d q e n a : R) (h : d * n = q * e) :
    e * (n + a * q) = n * (e + a * d) := by
  linear_combination -a * h

theorem clearedSlope_shift_line (d q e n a : R) (h : d * n = q * e) :
    d * (n + a * q) = q * (e + a * d) := by
  linear_combination h

theorem clearedPolynomial_normalize_x
    (a₁ a₂ a₃ x₁ x₂ y₁ d q δ : R) (hd : d * δ = 1) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 0 * δ ^ 3 =
      (q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂ := by
  change (d * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2)) * δ ^ 3 = _
  calc
    _ = (q * δ) ^ 2 * (d * δ) + a₁ * (q * δ) * (d * δ) ^ 2 -
        (a₂ + x₁ + x₂) * (d * δ) ^ 3 := by ring
    _ = _ := by rw [hd]; ring

theorem clearedPolynomial_normalize_y
    (a₁ a₂ a₃ x₁ x₂ y₁ d q δ : R) (hd : d * δ = 1) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q 1 * δ ^ 3 =
      -((q * δ) * (((q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂) - x₁) + y₁) -
        a₁ * ((q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂) - a₃ := by
  change (-(q + a₁ * d) * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2) +
    (q * x₁ - d * y₁ - a₃ * d) * d ^ 2) * δ ^ 3 = _
  calc
    _ = -((q * δ) + a₁ * (d * δ)) *
        ((q * δ) ^ 2 + a₁ * (q * δ) * (d * δ) - (a₂ + x₁ + x₂) * (d * δ) ^ 2) +
      ((q * δ) * x₁ - (d * δ) * y₁ - a₃ * (d * δ)) * (d * δ) ^ 2 := by ring
    _ = _ := by rw [hd]; ring

/-- The line equation permits exchanging the two input anchors without division. -/
theorem clearedAdditionPolynomialTriple_swap_points
    (a₁ a₂ a₃ x₁ x₂ y₁ y₂ d q : R)
    (hline : (x₂-x₁)*q = (y₂-y₁)*d) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₂ x₁ y₂ d q =
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q := by
  ext i
  fin_cases i
  · dsimp [clearedAdditionPolynomialTriple]
    ring
  · dsimp [clearedAdditionPolynomialTriple]
    linear_combination d^2*hline
  · rfl

/-- Simultaneous sign reversal multiplies the homogeneous triple by -1. -/
theorem clearedAdditionPolynomialTriple_neg_pair
    (a₁ a₂ a₃ x₁ x₂ y₁ d q : R) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ (-d) (-q) =
      fun i => -clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q i := by
  ext i
  fin_cases i <;> dsimp [clearedAdditionPolynomialTriple] <;> ring

/-- Cross compatibility is unchanged when the second formula uses swapped inputs. -/
theorem clearedAdditionPolynomialTriple_cross_swapped
    (a₁ a₂ a₃ x₁ x₂ y₁ y₂ d q e n : R)
    (hpair : d*n = q*e) (hline : (x₂-x₁)*n = (y₂-y₁)*e) (i j : Fin 3) :
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q i *
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₂ x₁ y₂ e n j =
    clearedAdditionPolynomialTriple a₁ a₂ a₃ x₁ x₂ y₁ d q j *
      clearedAdditionPolynomialTriple a₁ a₂ a₃ x₂ x₁ y₂ e n i := by
  rw [clearedAdditionPolynomialTriple_swap_points _ _ _ _ _ _ _ _ _ hline]
  exact clearedAdditionPolynomialTriple_cross _ _ _ _ _ _ _ _ _ _ hpair i j

end VasiuICM.WeierstrassCubic
