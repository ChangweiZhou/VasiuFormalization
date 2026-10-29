import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant

/-! Denominator-cleared equation for the candidate degree-three rational map.
This algebraic identity does not extend the map over the excluded points,
construct a projective morphism, identify its kernel, or prove a quotient. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

def xNumerator (a b x : R) : R := x ^ 3 + a * b * x + b ^ 2

def yNumerator (a b x y : R) : R :=
  y * x ^ 3 - b * ((a * x + 2 * b) * y + (a * x + b) ^ 2)

theorem cleared_rational_equation (a b x y : R) :
    yNumerator a b x y ^ 2 + a * xNumerator a b x * yNumerator a b x y * x +
      b * yNumerator a b x y * x ^ 3 - xNumerator a b x ^ 3 +
      5 * a * b * xNumerator a b x * x ^ 4 + (a ^ 3 * b + 7 * b ^ 2) * x ^ 6 =
    (x ^ 3 - a * b * x - 2 * b ^ 2) ^ 2 * (y ^ 2 + a * x * y + b * y - x ^ 3) := by
  unfold xNumerator yNumerator
  ring

theorem cleared_rational_equation_of_source (a b x y : R)
    (h : y ^ 2 + a * x * y + b * y = x ^ 3) :
    yNumerator a b x y ^ 2 + a * xNumerator a b x * yNumerator a b x y * x +
      b * yNumerator a b x y * x ^ 3 - xNumerator a b x ^ 3 +
      5 * a * b * xNumerator a b x * x ^ 4 + (a ^ 3 * b + 7 * b ^ 2) * x ^ 6 = 0 := by
  rw [cleared_rational_equation, h, sub_self, mul_zero]

#print axioms cleared_rational_equation
#print axioms cleared_rational_equation_of_source
end VasiuICM.DeuringThreeCandidate
