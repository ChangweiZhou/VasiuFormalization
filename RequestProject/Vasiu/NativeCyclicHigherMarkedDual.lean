import RequestProject.Vasiu.NativeCyclicHigherMarkedFamilyData
import RequestProject.Vasiu.NativeCubicCyclicDualGroupHom

/-! The existing actual dual on the SAME higher-marked quotient, retaining
its literal higher-family hom rather than introducing a new quotient. -/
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

def nativeCyclicHigherMarkedDualHom :
    (nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.toCommGroupSchemeOver.overObj ⟶
      (projectiveCommGroupScheme W).overObj := by
  let G := projectiveCommGroupScheme W
  let A0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A
  let B0 := G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B
  let hu0 := nativeCyclicUpperThreeDegreeUnit d N hu
  let hb0 := nativeCyclicUpperBasis_lowerThreeDegree W d N hd hu A B hb
  exact nativeCyclicDualOverHom W d (nativeCyclicUpperDegreeUnit d 3 hu0)
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 A0)
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3 B0) hd
    (nativeCyclicUpperBasis_lower W d 3 hd hu0 A0 B0 hb0)

instance nativeCyclicHigherMarkedDualHom_isMonHom :
    IsMonHom (nativeCyclicHigherMarkedDualHom W d N hd hu A B hb) := by
  unfold nativeCyclicHigherMarkedDualHom
  infer_instance

theorem nativeCyclicHigherMarkedHom_dual :
    nativeCyclicHigherMarkedHom W d N hd hu A B hb ≫
      nativeCyclicHigherMarkedDualHom W d N hd hu A B hb =
      (projectiveCommGroupScheme W).mulByNOver d := by
  apply Over.OverMorphism.ext
  exact nativeCyclicQuotientProjection_dual W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N A))
    ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N B)) hd
    (nativeCyclicUpperBasis_lower W d 3 hd (nativeCyclicUpperThreeDegreeUnit d N hu)
      _ _ (nativeCyclicUpperBasis_lowerThreeDegree W d N hd hu A B hb))

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedDualHom_isMonHom
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherMarkedHom_dual
