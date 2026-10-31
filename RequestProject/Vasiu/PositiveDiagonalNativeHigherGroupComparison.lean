import RequestProject.Vasiu.PositiveDiagonalNativeHigherMarkedReadback

/-! Actual higher-marked comparison as a native group isomorphism over ℂ.
Its ordered section equalities are literal, not consequences of kernel
cardinality or a transported group law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeHigherGroupComparisonElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hN : 0 < N) (hd2 : 2 ≤ d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ))

def identityHigherComparisonSchemeIso := (M.identityHigherQuotient_comparison N hN hd2 hu).choose

theorem identityHigherComparisonSchemeIso_projection :
    (identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left ≫
      (M.identityHigherComparisonSchemeIso N hN hd2 hu).hom = M.hom :=
  (M.identityHigherQuotient_comparison N hN hd2 hu).choose_spec

def identityHigherComparisonGroupIso :
    Grp.mk (identityHigherFamily (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).family.toCommGroupSchemeOver.overObj ≅
    Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj := by
  let G := projectiveCommGroupScheme (model J)
  let H := (identityHigherFamily (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).family.toCommGroupSchemeOver
  let K := projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))
  let q := identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu
  let r : G.overObj ⟶ K.overObj := Over.homMk M.hom M.over_base
  letI : IsMonHom r := M.group
  have hq := nativeCyclicHigherMarkedHom_finiteEtale_surjective (model J) d N hd2 hu
    (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
    (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
    (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)
  letI : Etale q.left := hq.2.1
  letI : Surjective q.left := hq.2.2
  exact G.etaleQuotientComparisonGroupIso H K q r
    (M.identityHigherComparisonSchemeIso N hN hd2 hu)
    (M.identityHigherComparisonSchemeIso_projection N hN hd2 hu)

theorem identityHigherComparisonGroupIso_hom_left :
    (M.identityHigherComparisonGroupIso N hN hd2 hu).hom.hom.hom.left =
      (M.identityHigherComparisonSchemeIso N hN hd2 hu).hom := rfl

@[reassoc] theorem identityHigherComparisonGroupIso_projection :
    (identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left ≫
      (M.identityHigherComparisonGroupIso N hN hd2 hu).hom.hom.hom.left = M.hom := by
  rw [identityHigherComparisonGroupIso_hom_left,identityHigherComparisonSchemeIso_projection]

theorem identityHigherComparisonGroupIso_first :
    (nativeCyclicHigherMarkedFirst (model J) d N hd2 hu
      (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)).val ≫
      (M.identityHigherComparisonGroupIso N hN hd2 hu).hom.hom.hom.left =
    (periodNativeFirstSection (positiveDiagonalPeriodHodge J d hd) (3*N)
      (Nat.mul_pos (by decide) hN)).val :=
  M.identityHigherComparison_first N hN hd2 hu _
    (M.identityHigherComparisonGroupIso_projection N hN hd2 hu)

theorem identityHigherComparisonGroupIso_second :
    (nativeCyclicHigherMarkedSecond (model J) d N hd2 hu
      (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)).val ≫
      (M.identityHigherComparisonGroupIso N hN hd2 hu).hom.hom.hom.left =
    (periodNativeSecondSection (positiveDiagonalPeriodHodge J d hd) (3*N)
      (Nat.mul_pos (by decide) hN)).val :=
  M.identityHigherComparison_second N hN hd2 hu _
    (M.identityHigherComparisonGroupIso_projection N hN hd2 hu)
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherComparisonGroupIso
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherComparisonGroupIso_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherComparisonGroupIso_second
