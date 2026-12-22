import RequestProject.Vasiu.DeuringThreeCandidateOriginIdentity
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Native target projective equation on the explicit origin neighborhood. -/
namespace VasiuICM.DeuringThreeCandidate
variable {R S : Type*} [CommRing R] [CommRing S]

theorem targetCurve_map (f : R →+* S) (a b : R) :
    (targetCurve a b).map f = targetCurve (f a) (f b) := by
  ext <;> simp [WeierstrassCurve.map, targetCurve, map_ofNat, map_natCast]

theorem map_originH (f : R →+* S) (a b u v : R) :
    f (originH a b u v) = originH (f a) (f b) (f u) (f v) := by
  simp [originH, originG]

theorem origin_target_equation (a b u v z : R)
    (hs : v * originG a b u v = u ^ 3) (hz : originH a b u v * z = 1) :
    (targetCurve a b).toProjective.Equation ![u * originL a b u v * z, 1, u ^ 3 * z] := by
  have hp : (targetCurve a b).toProjective.Equation
      ![u * originL a b u v, originH a b u v, u ^ 3] := by
    have h := origin_cleared_equation a b u v
    rw [hs, sub_self, mul_zero] at h
    rw [WeierstrassCurve.Projective.equation_iff]
    simp only [targetCurve, WeierstrassCurve.Projective.fin3_def_ext, zero_mul, add_zero]
    linear_combination h
  have hu : IsUnit z := IsUnit.of_mul_eq_one_right (originH a b u v) hz
  have hscaled := ((targetCurve a b).toProjective.equation_smul
    ![u * originL a b u v, originH a b u v, u ^ 3] hu).mpr hp
  have heq : z • ![u * originL a b u v, originH a b u v, u ^ 3] =
      ![u * originL a b u v * z, 1, u ^ 3 * z] := by
    ext i
    fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul, mul_comm]
    · change z * originH a b u v = 1
      rw [mul_comm, hz]
    · simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  simpa only [heq] using! hscaled

#print axioms targetCurve_map
#print axioms origin_target_equation
end VasiuICM.DeuringThreeCandidate
