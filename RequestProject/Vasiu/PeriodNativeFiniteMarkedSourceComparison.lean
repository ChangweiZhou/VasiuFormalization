import RequestProject.Vasiu.PositiveDiagonalNativeUnitHigherMarkedReadback
import RequestProject.Vasiu.NativeCyclicHigherSourceIsoLabels

/-! Reuse the EXISTING original source-group quotient comparison, then the
produced unit-marked period comparison. This is not a new quotient bridge. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic IntegralMatrixReduction
local instance finiteMarkedSourceComparisonElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)

abbrev periodMatrixHigherFirst (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N)))) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (projectiveCommGroupScheme (model J)).hom :=
  affinePointToSection (model J) (periodLevelMatrixPoint J (d*(3*N))
    (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) C (1,0))
abbrev periodMatrixHigherSecond (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N)))) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (projectiveCommGroupScheme (model J)).hom :=
  affinePointToSection (model J) (periodLevelMatrixPoint J (d*(3*N))
    (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) C (0,1))
def periodMatrixHigherBasis (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N)))) :=
  periodLevelMatrix_isDrinfeldBasis J (d*(3*N)) (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) C

variable (J K : HodgeDomain) (d N : ℕ) [NeZero d] [NeZero N]
  (hd : 0<d) (hN : 0<N) (hd2 : 2≤d) (hu : IsUnit ((d*(3*N):ℕ):ℂ))
  (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*(3*N)))) (u : (ZMod (d*(3*N)))ˣ)
  (G : Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
    Grp.mk (projectiveCommGroupScheme (model K)).overObj)
  (hpoint : ∀ x : ZMod (d*(3*N)) × ZMod (d*(3*N)),
    (affinePointToSection (model J) (periodLevelMatrixPoint J (d*(3*N))
      (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) C x)).val ≫ G.hom.hom.hom.left =
    (affinePointToSection (model K) (periodLevelMatrixPoint K (d*(3*N))
      (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) (diagonalUnit u) x)).val)

def periodMatrixHigherFamily : OriginalMarkedFamily ℂ := nativeCyclicHigherMarkedFamily (model J) d N hd2 hu
  (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
  (periodMatrixHigherBasis J d N hd hN C)

def periodMatrixHigherGroup : CommGroupSchemeOver (Spec (CommRingCat.of ℂ)) :=
  (periodMatrixHigherFamily J d N hd hN hd2 hu C).family.toCommGroupSchemeOver

def periodMatrixHigherHom : (projectiveCommGroupScheme (model J)).overObj ⟶
    (periodMatrixHigherGroup J d N hd hN hd2 hu C).overObj :=
  nativeCyclicHigherMarkedHom (model J) d N hd2 hu
    (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
    (periodMatrixHigherBasis J d N hd hN C)

def periodMatrixHigherOutputFirst : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ)))
    (periodMatrixHigherGroup J d N hd hN hd2 hu C).hom :=
  nativeCyclicHigherMarkedFirst (model J) d N hd2 hu
    (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
    (periodMatrixHigherBasis J d N hd hN C)

def periodMatrixHigherOutputSecond : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ)))
    (periodMatrixHigherGroup J d N hd hN hd2 hu C).hom :=
  nativeCyclicHigherMarkedSecond (model J) d N hd2 hu
    (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
    (periodMatrixHigherBasis J d N hd hN C)

include hpoint in
theorem periodFiniteSourceFirstAlignment :
    schemeHomOverToOverHom (periodMatrixHigherFirst J d N hd hN C) ≫ G.hom.hom.hom =
      schemeHomOverToOverHom (periodUnitHigherFirst K d N hd hN u) := by
  apply Over.OverMorphism.ext
  exact hpoint (1,0)

include hpoint in
theorem periodFiniteSourceSecondAlignment :
    schemeHomOverToOverHom (periodMatrixHigherSecond J d N hd hN C) ≫ G.hom.hom.hom =
      schemeHomOverToOverHom (periodUnitHigherSecond K d N hd hN u) := by
  apply Over.OverMorphism.ext
  exact hpoint (0,1)

def periodUnitHigherNativeGroup : CommGroupSchemeOver (Spec (CommRingCat.of ℂ)) :=
  (PositiveDiagonalNativePeriodMorphism.unitHigherFamily
    (J:=K) (d:=d) (hd:=hd) N hN hd2 hu u).family.toCommGroupSchemeOver

def periodFiniteSourceQuotientGroupIso :
    Grp.mk (periodMatrixHigherGroup J d N hd hN hd2 hu C).overObj ≅
      Grp.mk (periodUnitHigherNativeGroup K d N hd hN hd2 hu u).overObj := by
  unfold periodMatrixHigherGroup periodMatrixHigherFamily periodUnitHigherNativeGroup
    PositiveDiagonalNativePeriodMorphism.unitHigherFamily
  exact nativeCyclicHigherSourceGroupIso (model J) (model K) d N hd2 hu
    (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
    (periodUnitHigherFirst K d N hd hN u) (periodUnitHigherSecond K d N hd hN u)
    (periodMatrixHigherBasis J d N hd hN C) (periodUnitHigher_basis K d N hd hN u) G
    (by apply Over.OverMorphism.ext; exact hpoint (1,0))

def periodNativeFiniteMarkedComparison :
    Grp.mk (periodMatrixHigherGroup J d N hd hN hd2 hu C).overObj ≅
      Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge K d hd))).overObj :=
  periodFiniteSourceQuotientGroupIso J K d N hd hN hd2 hu C u G hpoint ≪≫
    (positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso N hN hd2 hu u

include hpoint in
theorem periodNativeFiniteMarkedComparison_projection :
    (periodMatrixHigherHom J d N hd hN hd2 hu C).left ≫
      (periodNativeFiniteMarkedComparison J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left =
    G.hom.hom.hom.left ≫ (positiveDiagonalNativePeriodMorphism K d hd).hom := by
  change (periodMatrixHigherHom J d N hd hN hd2 hu C).left ≫
    ((periodFiniteSourceQuotientGroupIso J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left ≫
      ((positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left) = _
  dsimp only [periodFiniteSourceQuotientGroupIso,periodMatrixHigherHom,id]
  rw [← Category.assoc,nativeCyclicHigherSourceGroupIso_hom_left,
    nativeCyclicHigherSourceIso_projection,Category.assoc]
  rw [PositiveDiagonalNativePeriodMorphism.unitHigherComparisonGroupIso_projection]
  rfl

include hpoint in
theorem periodNativeFiniteMarkedComparison_first :
    (periodMatrixHigherOutputFirst J d N hd hN hd2 hu C).val ≫
      (periodNativeFiniteMarkedComparison J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (1,0))).val := by
  change (periodMatrixHigherOutputFirst J d N hd hN hd2 hu C).val ≫
    ((periodFiniteSourceQuotientGroupIso J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left ≫
      ((positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left) = _
  dsimp only [periodFiniteSourceQuotientGroupIso,periodMatrixHigherOutputFirst,id]
  rw [← Category.assoc,nativeCyclicHigherSourceGroupIso_hom_left,nativeCyclicHigherSourceIso_higher_first]
  exact (positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso_first N hN hd2 hu u

include hpoint in
theorem periodNativeFiniteMarkedComparison_second :
    (periodMatrixHigherOutputSecond J d N hd hN hd2 hu C).val ≫
      (periodNativeFiniteMarkedComparison J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (0,1))).val := by
  change (periodMatrixHigherOutputSecond J d N hd hN hd2 hu C).val ≫
    ((periodFiniteSourceQuotientGroupIso J K d N hd hN hd2 hu C u G hpoint).hom.hom.hom.left ≫
      ((positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left) = _
  dsimp only [periodFiniteSourceQuotientGroupIso,periodMatrixHigherOutputSecond,id]
  rw [← Category.assoc,nativeCyclicHigherSourceGroupIso_hom_left]
  rw [nativeCyclicHigherSourceIso_higher_second (model J) (model K) d N hd2 hu
    (periodMatrixHigherFirst J d N hd hN C) (periodMatrixHigherSecond J d N hd hN C)
    (periodUnitHigherFirst K d N hd hN u) (periodUnitHigherSecond K d N hd hN u)
    (periodMatrixHigherBasis J d N hd hN C) (periodUnitHigher_basis K d N hd hN u) G
    (by apply Over.OverMorphism.ext; exact hpoint (1,0))
    (by apply Over.OverMorphism.ext; exact hpoint (0,1))]
  exact (positiveDiagonalNativePeriodMorphism K d hd).unitHigherComparisonGroupIso_second N hN hd2 hu u

include hpoint in
theorem exists_periodNativeFiniteMarkedSourceComparison :
    ∃ T : Grp.mk (periodMatrixHigherGroup J d N hd hN hd2 hu C).overObj ≅
      Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge K d hd))).overObj,
      (periodMatrixHigherHom J d N hd hN hd2 hu C).left ≫ T.hom.hom.hom.left =
        G.hom.hom.hom.left ≫ (positiveDiagonalNativePeriodMorphism K d hd).hom ∧
      (periodMatrixHigherOutputFirst J d N hd hN hd2 hu C).val ≫ T.hom.hom.hom.left =
        (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
          (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
            (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (1,0))).val ∧
      (periodMatrixHigherOutputSecond J d N hd hN hd2 hu C).val ≫ T.hom.hom.hom.left =
        (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
          (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
            (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (0,1))).val := by
  exact ⟨periodNativeFiniteMarkedComparison J K d N hd hN hd2 hu C u G hpoint,
    periodNativeFiniteMarkedComparison_projection J K d N hd hN hd2 hu C u G hpoint,
    periodNativeFiniteMarkedComparison_first J K d N hd hN hd2 hu C u G hpoint,
    periodNativeFiniteMarkedComparison_second J K d N hd hN hd2 hu C u G hpoint⟩
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodFiniteSourceQuotientGroupIso
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeFiniteMarkedComparison_projection
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeFiniteMarkedComparison_first
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeFiniteMarkedComparison_second
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_periodNativeFiniteMarkedSourceComparison
