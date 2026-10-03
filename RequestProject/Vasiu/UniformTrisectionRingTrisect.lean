import RequestProject.Vasiu.UniformTrisectionStep

/-! # The trisection numerator equations over the actual coefficient rings

The existing isogeny identities imply the two tripling numerator equations
in arbitrary commutative rings. No field point or ambient scheme group law
is used. The scaling identities retain the existing lambda coordinates.
-/
namespace VasiuICM.UniformTrisection
open TripleFormula PolyNormalForm
variable {S : Type*} [CommRing S] (al w u t v : S)
variable (hw : w ^ 2 + w + 1 = 0)
variable (ht : t ^ 3 = u ^ 3 + 3 * al * u * t + (al ^ 3 - 1))
variable (hv : v ^ 3 = rad al w u t)

include hw ht hv in
theorem normalized_numerator_X :
    npoly (3 * al) (al ^ 3 - 1) (xP al w u t v) =
      (u * t) * psi3 (3 * al) (al ^ 3 - 1) (xP al w u t v) ^ 2 := by
  have hφ := phiX hw ht hv
  rw [npoly_eq, psi3_eq, ntil_of_phi al hφ, hφ]
  linear_combination xP al w u t v ^ 6 * xq_trisect ht

include hw ht hv in
theorem normalized_numerator_Y :
    omegaPoly (3 * al) (al ^ 3 - 1) (xP al w u t v) (yP al w u t v) =
      u ^ 3 * psi3 (3 * al) (al ^ 3 - 1) (xP al w u t v) ^ 3 := by
  have hφ := phiX hw ht hv
  have hφy := phiY hw ht hv
  rw [omega_eq, htil_of_phi al hφ hφy, psi3_eq, hφ]
  linear_combination xP al w u t v ^ 9 * yq_trisect ht

include hw ht hv in
theorem normalized_psi_isUnit (h3 : IsUnit (3 : S)) (hA : IsUnit (al ^ 3 - 1)) :
    IsUnit (psi3 (3 * al) (al ^ 3 - 1) (xP al w u t v)) := by
  let X := xP al w u t v
  have hφ : mX al X = X ^ 2 * xq al u t := phiX hw ht hv
  have hxprod : X * (X * xq al u t - X ^ 2 - 3 * al * (al ^ 3 - 1)) =
      (al ^ 3 - 1) ^ 2 := by
    unfold mX at hφ
    linear_combination -hφ
  have hx : IsUnit X := isUnit_of_mul_isUnit_left (hxprod.symm ▸ hA.pow 2)
  have hqprod := xq_add_mul ht
  have hq : IsUnit (xq al u t + 3 * al ^ 2) :=
    isUnit_of_mul_isUnit_left (hqprod.symm ▸ h3.neg)
  rw [psi3_eq, hφ, show X ^ 2 * xq al u t + 3 * al ^ 2 * X ^ 2 =
      X ^ 2 * (xq al u t + 3 * al ^ 2) by ring]
  exact (h3.mul hx).mul ((hx.pow 2).mul hq)

/-- Exact weight-eight scaling of the actual division polynomial. -/
theorem psi3_scale (lam a1 a3 x : S) :
    psi3 (lam * a1) (lam ^ 3 * a3) (lam ^ 2 * x) = lam ^ 8 * psi3 a1 a3 x := by
  unfold psi3
  ring

/-- Exact weight-eighteen scaling of the actual X numerator. -/
theorem npoly_scale (lam a1 a3 x : S) :
    npoly (lam * a1) (lam ^ 3 * a3) (lam ^ 2 * x) = lam ^ 18 * npoly a1 a3 x := by
  unfold npoly psi3
  ring

/-- Exact weight-twenty-seven scaling of the actual Y numerator. -/
theorem omega_scale (lam a1 a3 x y : S) :
    omegaPoly (lam * a1) (lam ^ 3 * a3) (lam ^ 2 * x) (lam ^ 3 * y) =
      lam ^ 27 * omegaPoly a1 a3 x y := by
  simp only [omegaPoly, OMEGA, TripleFormula.ev4, TripleFormula.ev3,
    TripleFormula.ev2, TripleFormula.ev1, peval]
  push_cast
  ring

end VasiuICM.UniformTrisection
#print axioms VasiuICM.UniformTrisection.normalized_numerator_X
#print axioms VasiuICM.UniformTrisection.normalized_numerator_Y
#print axioms VasiuICM.UniformTrisection.normalized_psi_isUnit
#print axioms VasiuICM.UniformTrisection.omega_scale
