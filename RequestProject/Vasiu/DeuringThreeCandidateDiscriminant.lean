import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.Ring

/-! Polynomial invariants of the candidate cyclic-three quotient equation.
Only coefficient identities are proved here: no rational map, scheme map,
isogeny, quotient property or kernel identification is asserted. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

def sourceCurve (a b : R) : WeierstrassCurve R := ⟨a, 0, b, 0, 0⟩
def targetCurve (a b : R) : WeierstrassCurve R :=
  ⟨a, 0, b, -5 * a * b, -(a ^ 3 * b) - 7 * b ^ 2⟩

theorem source_discriminant (a b : R) :
    (sourceCurve a b).Δ = b ^ 3 * (a ^ 3 - 27 * b) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, sourceCurve]
  ring

theorem target_discriminant (a b : R) :
    (targetCurve a b).Δ = b * (a ^ 3 - 27 * b) ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, targetCurve]
  ring

theorem source_cFour (a b : R) :
    (sourceCurve a b).c₄ = a * (a ^ 3 - 24 * b) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, sourceCurve]
  ring

theorem target_cFour (a b : R) :
    (targetCurve a b).c₄ = a * (a ^ 3 + 216 * b) := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, targetCurve]
  ring

#print axioms source_discriminant
#print axioms target_discriminant
#print axioms source_cFour
#print axioms target_cFour
end VasiuICM.DeuringThreeCandidate
