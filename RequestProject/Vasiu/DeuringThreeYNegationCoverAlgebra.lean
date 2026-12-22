import RequestProject.Vasiu.DeuringThreeTargetElliptic
import RequestProject.Vasiu.WeierstrassCubicNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra

/-! The two native Y-coordinates, before and after negation, cannot vanish
simultaneously on the Deuring source when b is a unit. -/
namespace VasiuICM.DeuringThreeCandidate
variable {F : Type*} [Field F]

theorem y_negY_not_both_zero (a b x y : F) (hb : b ≠ 0)
    (he : y ^ 2 + a * x * y + b * y = x ^ 3)
    (hy : y = 0) (hn : -y - a * x - b = 0) : False := by
  have hx : x = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    simpa only [hy, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using! he.symm
  apply hb
  simpa only [hy, hx, neg_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] using! hn

noncomputable section
universe u
open WeierstrassCubic
variable {R : Type u} [CommRing R] (a b : R)

theorem affine_source_equation_mapped {F : Type*} [CommRing F]
    (f : AffineCoordinateRing (sourceCurve a b) →+* F) :
    f (affineY (sourceCurve a b)) ^ 2 +
      f (algebraMap R _ a) * f (affineX (sourceCurve a b)) * f (affineY (sourceCurve a b)) +
      f (algebraMap R _ b) * f (affineY (sourceCurve a b)) =
      f (affineX (sourceCurve a b)) ^ 3 := by
  have h := affineCoordinateRing_equation_map (sourceCurve a b) f
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simpa only [WeierstrassCurve.map, sourceCurve, RingHom.comp_apply,
    map_zero, zero_mul, add_zero] using h

theorem affine_y_negY_not_both_zero {F : Type*} [Field F]
    (hb : IsUnit b) (f : AffineCoordinateRing (sourceCurve a b) →+* F)
    (hy : f (affineY (sourceCurve a b)) = 0)
    (hn : f (affineNegationRingHom (sourceCurve a b) (affineY (sourceCurve a b))) = 0) : False := by
  apply y_negY_not_both_zero
    (f (algebraMap R _ a)) (f (algebraMap R _ b))
    (f (affineX (sourceCurve a b))) (f (affineY (sourceCurve a b)))
    (isUnit_iff_ne_zero.mp ((hb.map (algebraMap R _)).map f))
    (affine_source_equation_mapped a b f) hy
  rw [affineNegationRingHom_Y, map_sub, map_sub, map_neg, map_mul] at hn
  exact hn

theorem affine_y_negY_span (hb : IsUnit b) :
    Ideal.span ({affineY (sourceCurve a b),
      affineNegationRingHom (sourceCurve a b) (affineY (sourceCurve a b))} :
      Set (AffineCoordinateRing (sourceCurve a b))) = ⊤ := by
  by_contra hproper
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  letI : M.IsMaximal := hM
  letI : Field (AffineCoordinateRing (sourceCurve a b) ⧸ M) := Ideal.Quotient.field M
  apply affine_y_negY_not_both_zero a b hb (Ideal.Quotient.mk M)
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))

end
end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.affine_source_equation_mapped
#print axioms VasiuICM.DeuringThreeCandidate.affine_y_negY_span
