import RequestProject.Vasiu.DeuringThreeCandidateOriginIdentity
import RequestProject.Vasiu.DeuringThreeCandidateRationalIdentity
import Mathlib.Tactic.LinearCombination

/-! Exact overlap algebra for the constructed affine and origin charts.
All relations below are literal coordinate and localization relations. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R : Type*} [CommRing R]

theorem originH_alternative (a b u v : R) :
    originH a b u v = originG a b u v -
      b * v * (a * u + 2 * b * v + (a * u + b * v) ^ 2) := by
  unfold originH originG
  ring

private theorem overlap_G (a b x y u v : R)
    (hx : x * v = u) (hy : y * v = 1)
    (hs : v * originG a b u v = u ^ 3) :
    originG a b u v = x ^ 3 * v ^ 2 := by
  calc
    _ = (y * v) * originG a b u v := by rw [hy, one_mul]
    _ = y * (v * originG a b u v) := by ring
    _ = y * u ^ 3 := by rw [hs]
    _ = (y * v) * (x ^ 3 * v ^ 2) := by rw [← hx]; ring
    _ = x ^ 3 * v ^ 2 := by rw [hy, one_mul]

theorem overlap_xNumerator (a b x y u v : R)
    (hx : x * v = u) (hy : y * v = 1)
    (hs : v * originG a b u v = u ^ 3) :
    v ^ 2 * xNumerator a b x = originL a b u v := by
  rw [originL, overlap_G a b x y u v hx hy hs, ← hx]
  unfold xNumerator
  ring

theorem overlap_yNumerator (a b x y u v : R)
    (hx : x * v = u) (hy : y * v = 1)
    (hs : v * originG a b u v = u ^ 3) :
    v ^ 3 * yNumerator a b x y = originH a b u v := by
  rw [originH_alternative, overlap_G a b x y u v hx hy hs, ← hx]
  unfold yNumerator
  linear_combination v ^ 2 * (x ^ 3 - a * b * x - 2 * b ^ 2) * hy

/-- The actual chart formulas satisfy the target Y/Z overlap identities. -/
theorem overlap_output_coordinates (a b x y u v z h : R)
    (hx : x * v = u) (hy : y * v = 1)
    (hs : v * originG a b u v = u ^ 3)
    (hz : x * z = 1) (hh : originH a b u v * h = 1) :
    (u ^ 3 * h) * (xNumerator a b x * z ^ 2) = u * originL a b u v * h ∧
    (u ^ 3 * h) * (yNumerator a b x y * z ^ 3) = 1 := by
  have h2 : u ^ 3 * z ^ 2 = u * v ^ 2 := by
    calc
      _ = u * v ^ 2 * (x * z) ^ 2 := by rw [← hx]; ring
      _ = u * v ^ 2 := by rw [hz]; ring
  have h3 : u ^ 3 * z ^ 3 = v ^ 3 := by
    calc
      _ = v ^ 3 * (x * z) ^ 3 := by rw [← hx]; ring
      _ = v ^ 3 := by rw [hz]; ring
  constructor
  · calc
      _ = h * xNumerator a b x * (u ^ 3 * z ^ 2) := by ring
      _ = u * (v ^ 2 * xNumerator a b x) * h := by rw [h2]; ring
      _ = u * originL a b u v * h := by rw [overlap_xNumerator a b x y u v hx hy hs]
  · calc
      _ = h * yNumerator a b x y * (u ^ 3 * z ^ 3) := by ring
      _ = (v ^ 3 * yNumerator a b x y) * h := by rw [h3]; ring
      _ = 1 := by rw [overlap_yNumerator a b x y u v hx hy hs, hh]

#print axioms overlap_xNumerator
#print axioms overlap_yNumerator
#print axioms overlap_output_coordinates
end VasiuICM.DeuringThreeCandidate
