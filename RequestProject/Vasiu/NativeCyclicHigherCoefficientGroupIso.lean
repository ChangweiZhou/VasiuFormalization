import RequestProject.Vasiu.NativeCyclicHigherCoefficientKernelAlignment
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientCurveEq

/-! Higher-marked quotient group comparison over an ARBITRARY coefficient
map and an actual aligned source equation/ordered higher pair. Kernel
alignment is derived, not supplied. This receiver is for the actual outgoing
swap coefficient map, which is not linear over the old CoordinateRing. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f=V)
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*N) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hA : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f A)=A')
variable (hB : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f B)=B')
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A' B')

local notation "huS" => cyclicCoefficient_level_unit f (d*(3*N)) hu

def nativeCyclicHigherCoefficientGroupIso :
    Grp.mk (nativeCyclicHigherMarkedFamily V d N hd huS A' B' hb').family.toCommGroupSchemeOver.overObj ≅
    Grp.mk ((nativeCyclicHigherMarkedFamily W d N hd hu A B hb).family.toCommGroupSchemeOver.baseChange
      (Spec.map (CommRingCat.ofHom f))).overObj :=
  nativeCyclicQuotientCoefficientCurveEqGroupIso W f V h d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d N hu))
    (nativeCyclicHigherKernelFirst W N A) (nativeCyclicHigherKernelSecond W N B)
    (nativeCyclicHigherKernelFirst V N A') (nativeCyclicHigherKernelSecond V N B')
    (cyclicCoefficientCurveEq_nestedKernel W f V h N A A' hA)
    (cyclicCoefficientCurveEq_nestedKernel W f V h N B B' hB) hd
    (nativeCyclicHigherKernel_basis W d N hd hu A B hb)
    (nativeCyclicHigherKernel_basis V d N hd huS A' B' hb')

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherCoefficientGroupIso
