import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Nilpotent conjugation linearization

This file verifies the algebraic calculation in corrected AE.3's second step.
The square-zero hypothesis `a*a=0` identifies `1-a` as the actual inverse of
`1+a`; the additional mixed quadratic vanishing then linearizes conjugation.
It also isolates the exact next-layer membership needed before passing to a
nilpotent quotient.
-/

namespace VasiuICM

universe uA

variable {A : Type uA} [Ring A]

/-- **Right inverse in corrected AE.3's square-zero layer.** -/
theorem one_add_mul_one_sub (a : A) (ha2 : a * a = 0) :
    (1 + a) * (1 - a) = 1 := by
  rw [show (1 + a) * (1 - a) = 1 - a * a by noncomm_ring, ha2]
  simp

/-- **Left inverse in corrected AE.3's square-zero layer.** -/
theorem one_sub_mul_one_add (a : A) (ha2 : a * a = 0) :
    (1 - a) * (1 + a) = 1 := by
  rw [show (1 - a) * (1 + a) = 1 - a * a by noncomm_ring, ha2]
  simp

/-- The explicit unit `1+a`, whose inverse is `1-a`, in the square-zero layer. -/
def oneAddUnit (a : A) (ha2 : a * a = 0) : Aˣ where
  val := 1 + a
  inv := 1 - a
  val_inv := one_add_mul_one_sub a ha2
  inv_val := one_sub_mul_one_add a ha2

/-- **Invertibility of the infinitesimal conjugating element in corrected
AE.3.**  The square-zero hypothesis is load-bearing here. -/
theorem one_add_isUnit (a : A) (ha2 : a * a = 0) : IsUnit (1 + a) := by
  exact ⟨oneAddUnit a ha2, rfl⟩

/-- **Expanded polynomial helper for corrected AE.3.**  This simpler
`(1-a)` identity needs only the mixed quadratic vanishing; it does not by itself
assert that `(1-a)` is an inverse. -/
theorem nilpotent_linearization_one_sub
    (a x : A) (haxa : a * x * a = 0) :
    (1 + a) * x * (1 - a) = x + (a * x - x * a) := by
  calc
    (1 + a) * x * (1 - a) = (x + a * x) * (1 - a) := by
      simp [add_mul]
    _ = x + a * x - (x * a + a * x * a) := by
      simp [mul_sub, add_mul, mul_assoc]
    _ = x + (a * x - x * a) := by rw [haxa]; noncomm_ring

/-- **Square-zero conjugation linearization in corrected AE.3.**  The
hypothesis `a*a=0` is load-bearing for interpreting `1-a` as the inverse of
`1+a`; `haxa` kills the remaining mixed quadratic term. -/
theorem nilpotent_conjugation_linearization
    (a x : A) (ha2 : a * a = 0) (haxa : a * x * a = 0) :
    (1 + a) * x * (1 - a) = x + (a * x - x * a) := by
  have _inverse_certificate : IsUnit (1 + a) := one_add_isUnit a ha2
  exact nilpotent_linearization_one_sub a x haxa

/-- **Actual unit-conjugation formulation of corrected AE.3's linearization.**
The inverse appearing here is the inverse in the unit group. -/
theorem nilpotent_conjugation_linearization_unit
    (a x : A) (ha2 : a * a = 0) (haxa : a * x * a = 0) :
    (oneAddUnit a ha2 : A) * x * ((↑((oneAddUnit a ha2)⁻¹) : A)) =
      x + (a * x - x * a) := by
  exact nilpotent_conjugation_linearization a x ha2 haxa

/-- **Submodule form of corrected AE.3's conjugation linearization.**  If a
submodule is stable under the linearized commutator correction, actual
conjugation by the square-zero unit keeps every member in that submodule. -/
theorem nilpotent_conjugation_mapsTo_submodule
    {S : Submodule ℤ A} (a : A) (ha2 : a * a = 0)
    (hquad : ∀ x : S, a * (x : A) * a = 0)
    (had : ∀ x : S, a * (x : A) - (x : A) * a ∈ S) :
    Set.MapsTo
      (fun x : A => (oneAddUnit a ha2 : A) * x *
        ((↑((oneAddUnit a ha2)⁻¹) : A))) S S := by
  intro x hx
  change (oneAddUnit a ha2 : A) * x *
    ((↑((oneAddUnit a ha2)⁻¹) : A)) ∈ S
  rw [nilpotent_conjugation_linearization_unit a x ha2 (hquad ⟨x, hx⟩)]
  exact S.add_mem hx (had ⟨x, hx⟩)

/-- **Exact ideal-layer adapter for corrected AE.3.**  `layer` models `N^j`,
`doubleLayer` models `N^(2j)`, and `nextLayer` models `N^(j+1)`.  The two fields
are precisely the multiplicative layer estimate and the numerical inclusion
needed before taking the quotient. -/
structure NilpotentIdealLayerInterface (A : Type uA) [Ring A] where
  layer : Submodule ℤ A
  doubleLayer : Submodule ℤ A
  nextLayer : Submodule ℤ A
  product_mem_doubleLayer : ∀ {a : A}, a ∈ layer → ∀ x : A,
    a * x * a ∈ doubleLayer
  doubleLayer_le_nextLayer : doubleLayer ≤ nextLayer

/-- **Quadratic term vanishes modulo the next nilpotent layer.**  In the exact
layer interface, `a*x*a` belongs to `nextLayer`, hence has zero class in the
corresponding quotient. -/
theorem quadratic_mem_nextLayer
    (D : NilpotentIdealLayerInterface A) {a : A} (ha : a ∈ D.layer)
    (x : A) : a * x * a ∈ D.nextLayer :=
  D.doubleLayer_le_nextLayer (D.product_mem_doubleLayer ha x)

end VasiuICM

#print axioms VasiuICM.nilpotent_conjugation_linearization
#print axioms VasiuICM.nilpotent_conjugation_linearization_unit
