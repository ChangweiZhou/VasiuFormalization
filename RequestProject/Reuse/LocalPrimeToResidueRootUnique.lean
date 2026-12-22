import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace VasiuICM
variable (A k : Type*) [CommRing A] [IsLocalRing A] [Field k]

theorem localPrimeToResidueRoot_unique (ρ : A →+* k)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal A)
    (n : ℕ) (hn : (n : k) ≠ 0) (x y : A)
    (hxy : ρ x = ρ y) (hx : ρ x ≠ 0) (hp : x^n = y^n) : x=y := by
  let t : A := ∑ i ∈ Finset.range n, x^i * y^(n-1-i)
  have ht : ρ t = (n:k) * (ρ x)^(n-1) := by
    dsimp [t]
    simp only [map_sum, map_mul, map_pow, ← hxy]
    exact geom_sum₂_self (ρ x) n
  have htn : ρ t ≠ 0 := by rw [ht]; exact mul_ne_zero hn (pow_ne_zero _ hx)
  have hunit : IsUnit t := by
    by_contra hu
    have hm : t ∈ IsLocalRing.maximalIdeal A := hu
    rw [← hker] at hm
    exact htn hm
  have hzero : t*(x-y)=0 := by
    rw [show t*(x-y)=x^n-y^n from geom_sum₂_mul x y n, hp, sub_self]
  exact sub_eq_zero.mp (hunit.mul_left_cancel (by simpa using! hzero))

end VasiuICM
