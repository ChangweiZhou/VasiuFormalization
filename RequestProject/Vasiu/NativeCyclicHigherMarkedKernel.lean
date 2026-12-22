import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData
import RequestProject.Vasiu.NativeCyclicNormalizedUpperKernel

/-! Exact nested kernel generators of the SAME higher-marked quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)

def nativeCyclicHigherKernelFirst :=
  (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A)

def nativeCyclicHigherKernelSecond :=
  (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)

include hd hu hb in
theorem nativeCyclicHigherKernel_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver d (𝟙 _)
      (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B) :=
  nativeCyclicUpperBasis_lower W d 3 hd (nativeCyclicUpperThreeDegreeUnit d N hu)
    _ _ (nativeCyclicUpperBasis_lowerThreeDegree W d N hd hu A B hb)

theorem nativeCyclicHigherMarkedHom_first_killed :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫
      nativeCyclicHigherMarkedHom W d N hd hu A B hb = 1 := by
  have h := nativeCyclicNormalizedUpper_first_killed W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb) 1
    (nativeCyclicHigherKernelFirst W N A) (pow_one _)
  simpa only [pow_one] using! h

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherKernel_basis
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedHom_first_killed
