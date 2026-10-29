import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant

/-! The regular candidate coordinates near the original point at infinity.
Only polynomial identities and denominator value at the origin are asserted. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

def originG (a b u v : R) := 1 + a * u + b * v
def originL (a b u v : R) := originG a b u v + b * v * (a * u + b * v)
def originH (a b u v : R) :=
  originG a b u v * (1 - b * v * (a * u + b * v)) - b ^ 2 * v ^ 2

def originRelationFactor (a b u v : R) :=
  -b * u ^ 3 * (a ^ 3 * u ^ 3 + 4 * a ^ 2 * b * u ^ 2 * v + 5 * a ^ 2 * u ^ 2 +
    3 * a * b ^ 2 * u * v ^ 2 + 11 * a * b * u * v + 6 * a * u - b ^ 3 * v ^ 3 +
    5 * b ^ 2 * v ^ 2 + 7 * b * u ^ 3 + 8 * b * v + 1)

theorem origin_cleared_equation (a b u v : R) :
    u ^ 3 * originH a b u v ^ 2 +
      a * (u * originL a b u v) * u ^ 3 * originH a b u v +
      b * (u ^ 3) ^ 2 * originH a b u v - (u * originL a b u v) ^ 3 +
      5 * a * b * (u * originL a b u v) * (u ^ 3) ^ 2 +
      (a ^ 3 * b + 7 * b ^ 2) * (u ^ 3) ^ 3 =
    originRelationFactor a b u v * (v * originG a b u v - u ^ 3) := by
  unfold originH originL originG originRelationFactor
  ring

@[simp] theorem originH_zero (a b : R) : originH a b 0 0 = 1 := by
  simp [originH, originG]
@[simp] theorem originL_zero (a b : R) : originL a b 0 0 = 1 := by
  simp [originL, originG]

#print axioms origin_cleared_equation
#print axioms originH_zero
end VasiuICM.DeuringThreeCandidate
