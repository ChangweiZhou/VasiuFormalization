import RequestProject.Vasiu.NativeCyclicUpperThreeClassifier
import RequestProject.Vasiu.NativeCyclicSameThreeMarkedHigherBasis

/-! The higher target markings live on the SAME quotient used by the actual
full-three classifier, with literal lower-three readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hunit : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hupper : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)

def nativeCyclicHigherMarkedFamily : OriginalMarkedFamily R :=
  nativeCyclicUpperThreeMarkedFamily W d hd (nativeCyclicUpperThreeDegreeUnit d N hunit)
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A)
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)
    (nativeCyclicUpperBasis_lowerThreeDegree W d N hd hunit A B hupper)

def nativeCyclicHigherMarkedHom :
    (projectiveCommGroupScheme W).overObj ⟶
      (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.toCommGroupSchemeOver.overObj := by
  let G := projectiveCommGroupScheme W
  let A₀ := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A
  let B₀ := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B
  let hu₀ := nativeCyclicUpperThreeDegreeUnit d N hunit
  let hb₀ := nativeCyclicUpperBasis_lowerThreeDegree W d N hd hunit A B hupper
  exact (nativeCyclicQuotientGroupHom W d (nativeCyclicUpperDegreeUnit d 3 hu₀)
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 A₀)
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 B₀) hd
    (nativeCyclicUpperBasis_lower W d 3 hd hu₀ A₀ B₀ hb₀)).hom.hom

instance nativeCyclicHigherMarkedHom_isMonHom :
    IsMonHom (nativeCyclicHigherMarkedHom W d N hd hunit A B hupper) := by
  unfold nativeCyclicHigherMarkedHom
  infer_instance

def nativeCyclicHigherMarkedFirst : SchemeHomOver (𝟙 (Spec (.of R)))
    (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.hom :=
  (projectiveCommGroupScheme W).cyclicImageFirst _
    (nativeCyclicHigherMarkedHom W d N hd hunit A B hupper) A

def nativeCyclicHigherMarkedSecond : SchemeHomOver (𝟙 (Spec (.of R)))
    (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.hom :=
  (projectiveCommGroupScheme W).cyclicDegreeImageSecond _ d
    (nativeCyclicHigherMarkedHom W d N hd hunit A B hupper) B

theorem nativeCyclicHigherMarked_basis :
    (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3*N) (𝟙 _) (nativeCyclicHigherMarkedFirst W d N hd hunit A B hupper)
      (nativeCyclicHigherMarkedSecond W d N hd hunit A B hupper) := by
  exact nativeCyclicSameThreeMarked_higherBasis W d N hd hunit A B hupper

theorem nativeCyclicHigherMarked_lower_first :
    (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (nativeCyclicHigherMarkedFirst W d N hd hunit A B hupper) =
      (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).first := by
  exact (projectiveCommGroupScheme W).cyclicImageFirst_nsmul _
    (nativeCyclicHigherMarkedHom W d N hd hunit A B hupper) N A

theorem nativeCyclicHigherMarked_lower_second :
    (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
      (𝟙 _) N (nativeCyclicHigherMarkedSecond W d N hd hunit A B hupper) =
      (nativeCyclicHigherMarkedFamily W d N hd hunit A B hupper).second := by
  exact (projectiveCommGroupScheme W).cyclicDegreeImageSecond_nsmul _ d
    (nativeCyclicHigherMarkedHom W d N hd hunit A B hupper) N B

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarked_basis
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarked_lower_first
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarked_lower_second
