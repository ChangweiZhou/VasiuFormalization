import RequestProject.Vasiu.DeuringThreeLocalizedEvaluationLaws
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual Y-chart is covered by u≠0 and H≠0. This is a unit-ideal
calculation on the native source ring, not an assumed global kernel cover. -/
namespace VasiuICM.DeuringThreeCandidate
variable {F : Type*} [Field F]

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


theorem originH_ne_zero_of_u_zero (a b u v : F)
    (hs : v * originG a b u v = u ^ 3) (hu : u = 0) : originH a b u v ≠ 0 := by
  subst u
  have hv : v * (1 + b * v) = 0 := by simpa only [originG, mul_zero, add_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using! hs
  rcases mul_eq_zero.mp hv with hv | hg
  · subst v
    simp [originH, originG]
  · have ht : b * v = -1 := by linear_combination hg
    have hh : originH a b 0 v = -1 := by
      unfold originH originG
      simp only [mul_zero, add_zero, zero_add]
      rw [hg, zero_mul, zero_sub, ← mul_pow, ht]
      ring
    rw [hh]
    exact neg_ne_zero.mpr one_ne_zero

variable {R : Type*} [CommRing R]

theorem origin_neighborhood_span (a b u v : R)
    (hs : v * originG a b u v = u ^ 3) :
    Ideal.span ({u, originH a b u v} : Set R) = ⊤ := by
  by_contra hproper
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  let f : R →+* R ⧸ M := Ideal.Quotient.mk M
  have hu : f u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hh : f (originH a b u v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hs' : f v * originG (f a) (f b) (f u) (f v) = f u ^ 3 := by
    simpa only [map_mul, map_originG, map_pow] using! congrArg f hs
  rw [map_originH] at hh
  exact originH_ne_zero_of_u_zero (f a) (f b) (f u) (f v) hs' hu hh

noncomputable section
universe u
open WeierstrassCubic WeierstrassCubicYChart
variable {A : Type u} [CommRing A] (a b : A)

theorem originY_source_equation :
    affineV (sourceCurve a b) * originG
        ((algebraMap A (YAffineRing (sourceCurve a b)) : A →+* YAffineRing (sourceCurve a b)) a)
        ((algebraMap A (YAffineRing (sourceCurve a b)) : A →+* YAffineRing (sourceCurve a b)) b)
        (affineU (sourceCurve a b)) (affineV (sourceCurve a b)) =
      affineU (sourceCurve a b) ^ 3 := by
  have h := yCoordinateRing_equation_map (sourceCurve a b)
    (RingHom.id (YAffineRing (sourceCurve a b)))
  rw [WeierstrassCurve.Projective.equation_iff] at h
  change (1 : YAffineRing (sourceCurve a b)) ^ 2 * affineV (sourceCurve a b) +
      algebraMap A _ a * affineU (sourceCurve a b) * 1 * affineV (sourceCurve a b) +
      algebraMap A _ b * 1 * affineV (sourceCurve a b) ^ 2 -
      (affineU (sourceCurve a b) ^ 3 +
        algebraMap A _ 0 * affineU (sourceCurve a b) ^ 2 * affineV (sourceCurve a b) +
        algebraMap A _ 0 * affineU (sourceCurve a b) * affineV (sourceCurve a b) ^ 2 +
        algebraMap A _ 0 * affineV (sourceCurve a b) ^ 3) = 0 at h
  simp only [map_zero, one_pow, one_mul, mul_one, zero_mul, add_zero] at h
  unfold originG
  linear_combination h

theorem originY_neighborhood_span :
    Ideal.span ({affineU (sourceCurve a b), originDenominator a b} :
      Set (YAffineRing (sourceCurve a b))) = ⊤ :=
  origin_neighborhood_span _ _ _ _ (originY_source_equation a b)

end
end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.origin_neighborhood_span
#print axioms VasiuICM.DeuringThreeCandidate.originY_source_equation
#print axioms VasiuICM.DeuringThreeCandidate.originY_neighborhood_span
