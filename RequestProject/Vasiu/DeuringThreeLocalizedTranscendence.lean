import RequestProject.Vasiu.TranscendentalCubicRationalCoordinate
import RequestProject.Vasiu.DeuringThreeLocalizedAffineMap
import RequestProject.Vasiu.NativeCubicPuncturedAffineChart
import RequestProject.Vasiu.WeierstrassCubicAffineRegularity

/-! The actual candidate affine X-coordinate is transcendental over the
coefficient field. No degree or kernel assertion is extracted from this. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic Polynomial
variable {K : Type u} [Field K] (a b : K)

theorem localizedX_transcendental : Transcendental K (localizedX a b) := by
  let A := AffineCoordinateRing (sourceCurve a b)
  letI : IsDomain A := inferInstanceAs (IsDomain (sourceCurve a b).toAffine.CoordinateRing)
  have hf : Function.Injective (algebraMap K[X] A) := by
    exact AdjoinRoot.of.injective_of_degree_ne_zero
      (f := (sourceCurve a b).toAffine.polynomial) (by rw [WeierstrassCurve.Affine.degree_polynomial]; decide)
  have hx : Transcendental K (affineX (sourceCurve a b)) := by
    change Transcendental K (algebraMap K[X] A (X : K[X]))
    exact (transcendental_algebraMap_iff (R := K) hf).mpr (Polynomial.transcendental_X K)
  have hreg : IsRegular (affineX (sourceCurve a b)) := by
    simpa only [map_zero, sub_zero] using! affineX_sub_base_isRegular (sourceCurve a b) 0
  have hi : Function.Injective (algebraMap A (LocalizedSource a b)) :=
    IsLocalization.injective (M := Submonoid.powers (affineX (sourceCurve a b))) _
      (Submonoid.powers_le.mpr hreg.mem_nonZeroDivisors)
  have hbase : (algebraMap K (LocalizedSource a b)).comp
      (RingEquiv.refl K).toRingHom =
      (sourceLocalizationMap a b).comp (algebraMap K A) := by
    ext r
    rfl
  exact (transcendental_ringHom_iff_of_comp_eq (RingEquiv.refl K)
    (sourceLocalizationMap a b) hi hbase).mpr hx

theorem outputX_cubic_relation :
    localizedX a b ^ 3 - outputX a b * localizedX a b ^ 2 +
      algebraMap K (LocalizedSource a b) (a * b) * localizedX a b +
      algebraMap K (LocalizedSource a b) (b ^ 2) = 0 := by
  have hm : outputX a b * localizedX a b ^ 2 =
      xNumerator (localizedBase a b a) (localizedBase a b b) (localizedX a b) := by
    unfold outputX
    calc
      _ = xNumerator (localizedBase a b a) (localizedBase a b b) (localizedX a b) *
          (localizedX a b * localizedInvX a b) ^ 2 := by ring
      _ = _ := by rw [localizedX_mul_inv]; ring
  change localizedX a b ^ 3 - outputX a b * localizedX a b ^ 2 +
      localizedBase a b (a * b) * localizedX a b + localizedBase a b (b ^ 2) = 0
  rw [map_mul, map_pow]
  unfold xNumerator at hm
  linear_combination -hm

theorem outputX_transcendental : Transcendental K (outputX a b) := by
  let A := AffineCoordinateRing (sourceCurve a b)
  letI : IsDomain A := inferInstanceAs (IsDomain (sourceCurve a b).toAffine.CoordinateRing)
  have hreg : IsRegular (affineX (sourceCurve a b)) := by
    simpa only [map_zero, sub_zero] using! affineX_sub_base_isRegular (sourceCurve a b) 0
  letI : IsDomain (LocalizedSource a b) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (affineX (sourceCurve a b)))
      (LocalizedSource a b) (Submonoid.powers_le.mpr hreg.mem_nonZeroDivisors)
  exact transcendental_of_cubic_coordinate_relation (localizedX a b) (outputX a b)
    (a * b) (b ^ 2) (localizedX_transcendental a b) (outputX_cubic_relation a b)

#print axioms localizedX_transcendental
#print axioms outputX_cubic_relation
#print axioms outputX_transcendental
end VasiuICM.DeuringThreeCandidate
