import RequestProject.Vasiu.UniformTrisectionProjectiveCurve
import RequestProject.Vasiu.UniformTrisectionRingTrisect
import RequestProject.Vasiu.WeierstrassCubicTriplingFibreUnivariate

/-! # The canonical coordinate map from the marked fibre algebra to L.T

The actual existing XN/YN trisection coordinates are unscaled by lambda and
satisfy the actual two numerator equations over L.S. The monic fibre algebra
therefore maps canonically to L.T. This is the forward map; bijectivity and
the whole projective fibre comparison are separate conclusions.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open TripleFormula WeierstrassCubic WeierstrassCubic.Tripling Polynomial
variable (L : TowerLevel)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- The existing lifted P coordinate, over the original curve coefficients. -/
def liftPx : L.T := L.xPT * algebraMap L.S L.T L.inverseLambda ^ 2
def liftPy : L.T := L.yPT * algebraMap L.S L.T L.inverseLambda ^ 3

theorem markedPx_scale : L.lam ^ 2 * L.markedPx = L.XP := by
  change L.lam ^ 2 * (L.XP * L.inverseLambda ^ 2) = _
  calc
    _ = L.XP * (L.lam * L.inverseLambda) ^ 2 := by ring
    _ = _ := by rw [L.lambda_mul_inverse]; simp

theorem markedPy_scale : L.lam ^ 3 * L.markedPy = L.YP := by
  change L.lam ^ 3 * (L.YP * L.inverseLambda ^ 3) = _
  calc
    _ = L.YP * (L.lam * L.inverseLambda) ^ 3 := by ring
    _ = _ := by rw [L.lambda_mul_inverse]; simp

theorem liftPx_scale : algebraMap L.S L.T L.lam ^ 2 * L.liftPx = L.xPT := by
  rw [liftPx]
  calc
    _ = L.xPT * (algebraMap L.S L.T L.lam * algebraMap L.S L.T L.inverseLambda) ^ 2 := by ring
    _ = _ := by rw [← map_mul, L.lambda_mul_inverse, map_one]; simp

theorem liftPy_scale : algebraMap L.S L.T L.lam ^ 3 * L.liftPy = L.yPT := by
  rw [liftPy]
  calc
    _ = L.yPT * (algebraMap L.S L.T L.lam * algebraMap L.S L.T L.inverseLambda) ^ 3 := by ring
    _ = _ := by rw [← map_mul, L.lambda_mul_inverse, map_one]; simp

theorem markedP_ring_equation :
    L.markedPy ^ 2 + L.a1 * L.markedPx * L.markedPy + L.a3 * L.markedPy = L.markedPx ^ 3 := by
  simpa [curve] using! (WeierstrassCurve.Affine.equation_iff _ _).mp L.markedP_equation

theorem markedP_D_isUnit : IsUnit (2 * L.markedPy + L.a1 * L.markedPx + L.a3) := by
  have he : L.lam ^ 3 * (2 * L.markedPy + L.a1 * L.markedPx + L.a3) =
      2 * L.YP + 3 * L.al * L.XP + (L.al ^ 3 - 1) := by
    calc
      _ = 2 * L.YP * (L.lam * L.inverseLambda) ^ 3 +
          (L.lam * L.a1) * L.XP * (L.lam * L.inverseLambda) ^ 2 + L.lam ^ 3 * L.a3 := by
        dsimp [markedPx, markedPy]
        ring
      _ = _ := by rw [L.lambda_mul_inverse, L.hA1, L.hA3]; ring
  exact isUnit_of_mul_isUnit_right (he.symm ▸ L.dP)

private theorem root_u_t :
    u2 L.uP * tP L.uP = algebraMap L.S L.T L.XP := by
  have h := congrArg (algebraMap (Tri1 L.YP) L.T) (ut_eq (XR := L.XP) L.uP)
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply, u2, tP] using! h

private theorem normalized_lift_N :
    npoly (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT =
      algebraMap L.S L.T L.XP *
        psi3 (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT ^ 2 := by
  obtain ⟨hw, ht, hv⟩ := tri_ring L.uP L.hw L.eqP
  have h := normalized_numerator_X _ _ _ _ _ hw ht hv
  change npoly _ _ L.xPT = (u2 L.uP * tP L.uP) * psi3 _ _ L.xPT ^ 2 at h
  rwa [L.root_u_t] at h

private theorem normalized_lift_Omega :
    omegaPoly (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT L.yPT =
      algebraMap L.S L.T L.YP *
        psi3 (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT ^ 3 := by
  obtain ⟨hw, ht, hv⟩ := tri_ring L.uP L.hw L.eqP
  have h := normalized_numerator_Y _ _ _ _ _ hw ht hv
  change omegaPoly _ _ L.xPT L.yPT = u2 L.uP ^ 3 * psi3 _ _ L.xPT ^ 3 at h
  rwa [u2_cube] at h

/-- The X equation of the actual marked projective fibre, in the original scaling. -/
theorem liftPx_numerator :
    npoly (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) L.liftPx =
      algebraMap L.S L.T L.markedPx *
        psi3 (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) L.liftPx ^ 2 := by
  let f : L.S →+* L.T := algebraMap L.S L.T
  obtain ⟨h1, h3⟩ := mapT_scaled f L.hA1 L.hA3
  have hn := npoly_scale (f L.lam) (f L.a1) (f L.a3) L.liftPx
  have hs := psi3_scale (f L.lam) (f L.a1) (f L.a3) L.liftPx
  rw [h1, h3, L.liftPx_scale] at hn hs
  have hp := congrArg f L.markedPx_scale
  simp only [map_mul, map_pow] at hp
  apply ((L.hlam.map f).pow 18).mul_left_cancel
  calc
    _ = npoly (3 * f L.al) (f L.al ^ 3 - 1) L.xPT := hn.symm
    _ = f L.XP * psi3 (3 * f L.al) (f L.al ^ 3 - 1) L.xPT ^ 2 := L.normalized_lift_N
    _ = _ := by rw [hs, ← hp]; ring

/-- The Y equation uses the exact existing Omega numerator in the original scaling. -/
theorem liftPy_numerator :
    omegaPoly (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) L.liftPx L.liftPy =
      algebraMap L.S L.T L.markedPy *
        psi3 (algebraMap L.S L.T L.a1) (algebraMap L.S L.T L.a3) L.liftPx ^ 3 := by
  let f : L.S →+* L.T := algebraMap L.S L.T
  obtain ⟨h1, h3⟩ := mapT_scaled f L.hA1 L.hA3
  have hn := omega_scale (f L.lam) (f L.a1) (f L.a3) L.liftPx L.liftPy
  have hs := psi3_scale (f L.lam) (f L.a1) (f L.a3) L.liftPx
  rw [h1, h3, L.liftPx_scale, L.liftPy_scale] at hn
  rw [h1, h3, L.liftPx_scale] at hs
  have hp := congrArg f L.markedPy_scale
  simp only [map_mul, map_pow] at hp
  apply ((L.hlam.map f).pow 27).mul_left_cancel
  calc
    _ = omegaPoly (3 * f L.al) (f L.al ^ 3 - 1) L.xPT L.yPT := hn.symm
    _ = f L.YP * psi3 (3 * f L.al) (f L.al ^ 3 - 1) L.xPT ^ 3 := L.normalized_lift_Omega
    _ = _ := by rw [hs, ← hp]; ring

abbrev PFibreAlgebra : Type := AffineMarkedFibreRing L.a1 L.a3 L.markedPx

/-- The canonical coefficient-preserving map, sending the actual X root to the existing lift. -/
def fibreToTrisection : L.PFibreAlgebra →ₐ[L.S] L.T :=
  AdjoinRoot.liftAlgHom (fibreXPolynomial L.a1 L.a3 L.markedPx)
    (Algebra.ofId L.S L.T) L.liftPx (by
      simpa only [fibreXPolynomial, npoly, psi3, Polynomial.eval₂_sub,
        Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_ofNat,
        Algebra.ofId_apply, map_ofNat, sub_eq_zero]
        using! L.liftPx_numerator)

@[simp] theorem fibreToTrisection_root :
    L.fibreToTrisection (fibreRoot L.a1 L.a3 L.markedPx) = L.liftPx :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.liftPx_numerator
#print axioms VasiuICM.UniformTrisection.TowerLevel.liftPy_numerator
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisection
