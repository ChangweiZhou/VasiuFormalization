import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.LinearCombination

/-! # The coefficient and polynomial identities for secant naturality

Three exact scaled coefficient identities reduce the transformed secant
coordinate formulas to elementary identities over arbitrary commutative
rings. No secant localization or division assumption occurs here.
-/

namespace VasiuICM.WeierstrassCubic

universe u
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

theorem variableChange_scaled_a₁ :
    (v.u : A) * (v • W).a₁ = W.a₁ + 2 * v.s := by
  rw [WeierstrassCurve.variableChange_a₁, ← mul_assoc, Units.mul_inv, one_mul]

theorem variableChange_scaled_a₂ :
    (v.u : A) ^ 2 * (v • W).a₂ = W.a₂ - v.s * W.a₁ + 3 * v.r - v.s ^ 2 := by
  rw [WeierstrassCurve.variableChange_a₂, ← mul_assoc, ← mul_pow,
    Units.mul_inv, one_pow, one_mul]

theorem variableChange_scaled_a₃ :
    (v.u : A) ^ 3 * (v • W).a₃ = W.a₃ + v.r * W.a₁ + 2 * v.t := by
  rw [WeierstrassCurve.variableChange_a₃, ← mul_assoc, ← mul_pow,
    Units.mul_inv, one_pow, one_mul]

namespace VariableChangeSecantAlgebra

/-- The secant X formula transforms by the original admissible X change. -/
theorem sumX_compatible (a₁ a₂ b₁ b₂ U S R l x₁ x₂ : A)
    (h₁ : U * b₁ = a₁ + 2 * S)
    (h₂ : U ^ 2 * b₂ = a₂ - S * a₁ + 3 * R - S ^ 2) :
    (U * l + S) ^ 2 + a₁ * (U * l + S) - a₂ -
        (U ^ 2 * x₁ + R) - (U ^ 2 * x₂ + R) =
      U ^ 2 * (l ^ 2 + b₁ * l - b₂ - x₁ - x₂) + R := by
  linear_combination -(U * l) * h₁ + h₂

/-- The negated secant Y formula transforms by the original admissible Y change. -/
theorem sumY_compatible (a₁ a₃ b₁ b₃ U S R T l x y z : A)
    (h₁ : U * b₁ = a₁ + 2 * S)
    (h₃ : U ^ 3 * b₃ = a₃ + R * a₁ + 2 * T) :
    -((U * l + S) * ((U ^ 2 * z + R) - (U ^ 2 * x + R)) +
        (U ^ 3 * y + (S * U ^ 2) * x + T)) -
        a₁ * (U ^ 2 * z + R) - a₃ =
      U ^ 3 * (-(l * (z - x) + y) - b₁ * z - b₃) + (S * U ^ 2) * z + T := by
  linear_combination (U ^ 2 * z) * h₁ + h₃

end VariableChangeSecantAlgebra
end VasiuICM.WeierstrassCubic
