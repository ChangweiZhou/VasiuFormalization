import RequestProject.Vasiu.DeuringThreeCandidateRationalIdentity
import Mathlib.Tactic.LinearCombination

/-! The candidate coordinate formula satisfies the target equation whenever
the source x coordinate has an actual inverse. No scheme extension asserted. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

theorem laurent_target_equation (a b x y z : R) (hx : x * z = 1)
    (hs : y ^ 2 + a * x * y + b * y = x ^ 3) :
    (yNumerator a b x y * z ^ 3) ^ 2 +
      a * (xNumerator a b x * z ^ 2) * (yNumerator a b x y * z ^ 3) +
      b * (yNumerator a b x y * z ^ 3) =
    (xNumerator a b x * z ^ 2) ^ 3 -
      5 * a * b * (xNumerator a b x * z ^ 2) - a ^ 3 * b - 7 * b ^ 2 := by
  let N := xNumerator a b x
  let M := yNumerator a b x y
  have h6 : x ^ 6 * z ^ 6 = 1 := pow_mul_pow_eq_one 6 hx
  have h5 : x ^ 6 * z ^ 5 = x := by
    calc
      _ = x * (x ^ 5 * z ^ 5) := by ring
      _ = x := by rw [pow_mul_pow_eq_one 5 hx, mul_one]
  have h3 : x ^ 6 * z ^ 3 = x ^ 3 := by
    calc
      _ = x ^ 3 * (x ^ 3 * z ^ 3) := by ring
      _ = x ^ 3 := by rw [pow_mul_pow_eq_one 3 hx, mul_one]
  have h2 : x ^ 6 * z ^ 2 = x ^ 4 := by
    calc
      _ = x ^ 4 * (x ^ 2 * z ^ 2) := by ring
      _ = x ^ 4 := by rw [pow_mul_pow_eq_one 2 hx, mul_one]
  let F := (M * z ^ 3) ^ 2 + a * (N * z ^ 2) * (M * z ^ 3) + b * (M * z ^ 3) -
    (N * z ^ 2) ^ 3 + 5 * a * b * (N * z ^ 2) + (a ^ 3 * b + 7 * b ^ 2)
  have hc : x ^ 6 * F = 0 := by
    calc
      _ = M ^ 2 * (x ^ 6 * z ^ 6) + a * N * M * (x ^ 6 * z ^ 5) +
          b * M * (x ^ 6 * z ^ 3) - N ^ 3 * (x ^ 6 * z ^ 6) +
          5 * a * b * N * (x ^ 6 * z ^ 2) + (a ^ 3 * b + 7 * b ^ 2) * x ^ 6 := by
            dsimp only [F]
            ring
      _ = 0 := by
        rw [h6, h5, h3, h2, mul_one, mul_one]
        exact cleared_rational_equation_of_source a b x y hs
  have hF : F = 0 := by
    calc
      F = (z ^ 6 * x ^ 6) * F := by rw [mul_comm (z ^ 6), h6, one_mul]
      _ = z ^ 6 * (x ^ 6 * F) := by ring
      _ = 0 := by rw [hc, mul_zero]
  dsimp only [F, M, N] at hF
  linear_combination hF

#print axioms laurent_target_equation
end VasiuICM.DeuringThreeCandidate
