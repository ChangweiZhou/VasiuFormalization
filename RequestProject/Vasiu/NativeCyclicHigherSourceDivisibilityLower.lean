import RequestProject.Vasiu.NativeCyclicUpperBasisThreeDegreeLower
import RequestProject.Vasiu.NativeGroupDivisibilityScalarComposition

/-! Genuine SAME-base source lowering from d*(3M) to d*(3N), N|M.
Both the lower unit and full basis are produced from the original upper
basis; no compatible lower source object is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic

theorem cyclicHigherLevel_factor (d N M : ℕ) (hNM : N ∣ M) :
    (d*(3*N))*(M/N) = d*(3*M) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_div_cancel' hNM]

theorem nativeCyclicHigherSource_lowerUnit {R : Type} [CommRing R]
    (d N M : ℕ) (hNM : N ∣ M)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R)) : IsUnit ((d*(3*N) : ℕ) : R) := by
  apply nativeCyclicUpperDegreeUnit (d*(3*N)) (M/N)
  simpa only [cyclicHigherLevel_factor d N M hNM] using! hunit

theorem nativeCyclicHigherSource_lowerBasis
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d N M : ℕ) [NeZero d] [NeZero N] [NeZero M] (hNM : N ∣ M) (hd : 2 ≤ d)
    (hunit : IsUnit ((d*(3*M) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*M)) (𝟙 _) A B) :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) A)
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (M/N) B) := by
  have hk : 0 < M/N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hNM) (NeZero.pos N)
  letI : NeZero (M/N) := ⟨Nat.ne_of_gt hk⟩
  have hunit' : IsUnit (((d*(3*N))*(M/N) : ℕ) : R) := by
    simpa only [cyclicHigherLevel_factor d N M hNM] using! hunit
  have hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver ((d*(3*N))*(M/N)) (𝟙 _) A B := by
    simpa only [cyclicHigherLevel_factor d N M hNM] using! hupper
  have hbound : 2 ≤ d*(3*N) := by
    have hle : d ≤ d*(3*N) := calc
      d = d*1 := by simp
      _ ≤ d*(3*N) := Nat.mul_le_mul_left d (NeZero.pos (3*N))
    exact hd.trans hle
  exact nativeCyclicUpperBasis_lower W (d*(3*N)) (M/N) hbound hunit' A B hb'
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSource_lowerBasis
