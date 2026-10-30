import RequestProject.Vasiu.NativeCyclicComplementaryFactors
import RequestProject.Vasiu.NativeCyclicComplementaryCompositeGeometry
import RequestProject.Vasiu.EpiMutualFactorizationIso

/-! The ACTUAL complementary double quotient is the original curve: both
comparison maps are produced by descent, and inverseness is forced by the
actual finite-étale-surjective quotient maps. No dual geometry is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

def cyclicComplementaryComparisonIso :
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.carrier ≅ projectiveScheme W := by
  let m := (projectiveCommGroupScheme W).mulByN d
  let q := (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left
  have hm := nativeMultiplication_ring_finiteEtale_surjective W d
    (nativeCyclicUpperDegreeUnit d 3 (nativeCyclicUpperThreeDegreeUnit d (d*N) hu))
  have hq := cyclicComplementaryComposite_finiteEtale_surjective R0 W d N hd hu A B hb
  letI : Etale m := hm.2.1
  letI : Surjective m := hm.2.2
  letI : Etale q := hq.2.1
  letI : Surjective q := hq.2.2
  letI : Epi m := Flat.epi_of_flat_of_surjective m
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  exact epiMutualFactorizationIso m q
    (cyclicComplementaryForwardFactor R0 W d N hd hu A B hb)
    (cyclicComplementaryReverseFactor R0 W d N hd hu A B hb)
    (cyclicComplementaryForwardFactor_spec R0 W d N hd hu A B hb)
    (cyclicComplementaryComposite_reverse R0 W d N hd hu A B hb)

@[reassoc] theorem cyclicComplementaryComparisonIso_projection :
    (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left ≫
      (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      (projectiveCommGroupScheme W).mulByN d :=
  cyclicComplementaryComposite_reverse R0 W d N hd hu A B hb

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_projection
