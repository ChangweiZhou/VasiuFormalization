import RequestProject.Vasiu.PositiveDiagonalNativeCyclicQuotientComparison
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientProjectionOverHom

/-! The produced comparison preserves both ORIGINAL group laws, by descent
along the already constructed native étale quotient. No group is transported. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeCyclicGroupPeriodElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (hd2 : 2 ≤ d) (hu : IsUnit (d:ℂ))

def nativeCyclicComparisonSchemeIso := (M.nativeCyclicQuotient_comparison hd2 hu).choose

@[reassoc] theorem nativeCyclicComparisonSchemeIso_projection :
    nativeCyclicGluedQuotientProjection (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd) ≫
      (M.nativeCyclicComparisonSchemeIso hd2 hu).hom = M.hom :=
  (M.nativeCyclicQuotient_comparison hd2 hu).choose_spec.1

def nativeCyclicComparisonGroupIso :
    Grp.mk (nativeCyclicQuotientCommGroup (model J) d hu
      (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
      (periodNativeFirstSecond_isDrinfeldBasis J d hd)).overObj ≅
    Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj := by
  let G := projectiveCommGroupScheme (model J)
  let H := nativeCyclicQuotientCommGroup (model J) d hu
    (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
    (periodNativeFirstSecond_isDrinfeldBasis J d hd)
  let K := projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))
  let q := nativeCyclicQuotientProjectionOverHom (model J) d hu
    (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
    (periodNativeFirstSecond_isDrinfeldBasis J d hd)
  let r : G.overObj ⟶ K.overObj := Over.homMk M.hom M.over_base
  letI : IsMonHom r := M.group
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective (model J) d hu
    (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
    (periodNativeFirstSecond_isDrinfeldBasis J d hd)
  letI : Etale q.left := hq.2.1
  letI : Surjective q.left := hq.2.2
  exact G.etaleQuotientComparisonGroupIso H K q r
    (M.nativeCyclicComparisonSchemeIso hd2 hu) (M.nativeCyclicComparisonSchemeIso_projection hd2 hu)

theorem nativeCyclicComparisonGroupIso_hom_left :
    (M.nativeCyclicComparisonGroupIso hd2 hu).hom.hom.hom.left =
      (M.nativeCyclicComparisonSchemeIso hd2 hu).hom := rfl

@[reassoc] theorem nativeCyclicComparisonGroupIso_projection :
    nativeCyclicGluedQuotientProjection (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd) ≫
      (M.nativeCyclicComparisonGroupIso hd2 hu).hom.hom.hom.left = M.hom := by
  rw [nativeCyclicComparisonGroupIso_hom_left,nativeCyclicComparisonSchemeIso_projection]

@[reassoc] theorem nativeCyclicComparisonGroupIso_point
    (P : (model J).toAffine.Point) :
    ((affinePointToSection (model J) P).val ≫
      nativeCyclicGluedQuotientProjection (model J) d hu
        (periodNativeFirstSection J d hd) (periodNativeSecondSection J d hd) hd2
        (periodNativeFirstSecond_isDrinfeldBasis J d hd)) ≫
      (M.nativeCyclicComparisonGroupIso hd2 hu).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (positiveDiagonalPeriodCurvePointHom J d hd P)).val := by
  rw [Category.assoc,nativeCyclicComparisonGroupIso_projection,M.point]
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.nativeCyclicComparisonGroupIso
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.nativeCyclicComparisonGroupIso_point
