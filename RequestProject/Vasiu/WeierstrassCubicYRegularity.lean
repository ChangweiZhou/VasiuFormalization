import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Regular.Pow

/-! # The actual affine-input localization in the Y chart is injective

The constant coefficient of the full Y-chart equation, as a polynomial in V,
is -U^3. It is a regular element of A[U], including for nonreduced A. This
proves that V is regular in the actual quotient without requiring a field.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open scoped Polynomial
open WeierstrassCubicYChart
universe u

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem adjoinRoot_root_regular_of_constant {R : Type u} [CommRing R]
    (f : R[X]) (hf : IsRegular (f.coeff 0)) : IsRegular (AdjoinRoot.root f) := by
  have hz : ∀ z : AdjoinRoot f, AdjoinRoot.root f*z = 0 → z = 0 := by
    intro z h
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    have hp : AdjoinRoot.mk f (Polynomial.X*p) = 0 := by
      simpa only [map_mul,AdjoinRoot.mk_X] using! h
    obtain ⟨q,hq⟩ := AdjoinRoot.mk_eq_zero.mp hp
    have hzero : f.coeff 0*q.coeff 0 = 0 := by
      have h0 := congrArg (fun p : R[X] => p.coeff 0) hq
      simpa only [Polynomial.coeff_X_mul_zero, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, zero_mul] using h0.symm
    have hq0 : q.coeff 0 = 0 := hf.left (by simpa only [mul_zero] using! hzero)
    obtain ⟨q',hq'⟩ := Polynomial.X_dvd_iff.mpr hq0
    have hp' : p = f*q' := by
      apply Polynomial.monic_X.isRegular.left
      calc
        Polynomial.X*p = f*q := hq
        _ = Polynomial.X*(f*q') := by rw [hq']; ring
    apply AdjoinRoot.mk_eq_zero.mpr
    exact ⟨q',hp'⟩
  have hleft : IsLeftRegular (AdjoinRoot.root f) := by
    intro a b h
    change AdjoinRoot.root f*a = AdjoinRoot.root f*b at h
    apply sub_eq_zero.mp
    apply hz
    rw [mul_sub,h,sub_self]
  exact (Commute.isRegular_iff (a := AdjoinRoot.root f)
    (fun b => Commute.all (AdjoinRoot.root f) b)).mpr hleft

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

theorem yPolynomial_coeff_zero : (yPolynomial W).coeff 0 = -(Polynomial.X^3 : A[X]) := by
  simp [yPolynomial,yDehomogenize,WeierstrassCurve.Projective.polynomial,
    WeierstrassCurve.Projective.fin3_def_ext]
  rw [← map_pow, Polynomial.coeff_C_zero]

theorem affineV_isRegular : IsRegular (affineV W) := by
  change IsRegular (AdjoinRoot.root (yPolynomial W))
  apply adjoinRoot_root_regular_of_constant
  rw [yPolynomial_coeff_zero]
  simpa only [neg_one_mul] using!
    (show IsUnit (-1 : A[X]) from isUnit_neg_one).isRegular.mul
      (Polynomial.monic_X.pow 3).isRegular

-- Mathlib v4.31: state the map with its ring-hom type so the quotient instance resolves.
theorem affineV_localization_injective : Function.Injective
    (algebraMap (YAffineRing W) (Localization.Away (affineV W)) :
      YAffineRing W →+* Localization.Away (affineV W)) :=
  IsLocalization.injective (M := Submonoid.powers (affineV W)) _
    (Submonoid.powers_le.mpr (affineV_isRegular W).mem_nonZeroDivisors)

end VasiuICM.WeierstrassCubic
