import RequestProject.Vasiu.NativeCyclicHigherMarkedKernel
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientSections
import RequestProject.Vasiu.NativeCyclicDegreeImageReadback

/-! Literal arbitrary and distinguished images on one actual higher quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)

def nativeCyclicHigherImage (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
    (projectiveCommGroupScheme W).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.hom :=
  nativeCyclicQuotientSectionImage W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb) P

theorem nativeCyclicHigherFirst_as_image :
    nativeCyclicHigherMarkedFirst W d N hd hu A B hb =
      nativeCyclicHigherImage W d N hd hu A B hb A := rfl

theorem nativeCyclicHigherSecond_as_image :
    nativeCyclicHigherMarkedSecond W d N hd hu A B hb =
      nativeCyclicHigherImage W d N hd hu A B hb
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d B) :=
  (projectiveCommGroupScheme W).cyclicDegreeImageSecond_eq_first_nsmul
    (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.toCommGroupSchemeOver d
    (nativeCyclicHigherMarkedHom W d N hd hu A B hb) B

theorem nativeCyclicHigherMarkedFirst_as_image :
    (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).first =
      nativeCyclicHigherImage W d N hd hu A B hb
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A) := rfl

theorem nativeCyclicHigherMarkedSecond_as_image :
    (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).second =
      nativeCyclicHigherImage W d N hd hu A B hb
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d
          ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)) :=
  (projectiveCommGroupScheme W).cyclicDegreeImageSecond_eq_first_nsmul
    (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.toCommGroupSchemeOver d
    (nativeCyclicHigherMarkedHom W d N hd hu A B hb)
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherFirst_as_image
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSecond_as_image
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedFirst_as_image
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedSecond_as_image
