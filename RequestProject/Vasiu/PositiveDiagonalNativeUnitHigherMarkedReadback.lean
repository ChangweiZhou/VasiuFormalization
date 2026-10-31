import RequestProject.Vasiu.PositiveDiagonalNativeUnitHigherSpecialization
import RequestProject.Vasiu.PositiveDiagonalNativeUnitTargetReadback

/-! The SAME unit-diagonal higher quotient comparison retains the exact
reduced unit in its first ordered target marking and the degree-weighted
second marking. Kernel equality alone is never used to erase marking data. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic IntegralMatrixReduction
local instance nativeUnitHigherMarkedElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0<d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hN : 0<N) (hd2 : 2≤d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ)) (u : (ZMod (d*(3*N)))ˣ)

@[reassoc] theorem unitHigherComparisonGroupIso_first :
    (nativeCyclicHigherMarkedFirst (model J) d N hd2 hu
      (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u)
      (periodUnitHigher_basis J d N hd hN u)).val ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge J d hd) (3*N)
        (Nat.mul_pos (by decide) hN)
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (1,0))).val := by
  change ((periodUnitHigherFirst J d N hd hN u).val ≫
    (unitHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).left) ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left = _
  rw [Category.assoc,unitHigherComparisonGroupIso_projection]
  exact M.unit_ordered_first (3*N) (Nat.mul_pos (by decide) hN) u

@[reassoc] theorem unitHigherComparisonGroupIso_second :
    (nativeCyclicHigherMarkedSecond (model J) d N hd2 hu
      (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u)
      (periodUnitHigher_basis J d N hd hN u)).val ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (periodLevelMatrixPoint (positiveDiagonalPeriodHodge J d hd) (3*N)
        (Nat.mul_pos (by decide) hN)
        (diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left (3*N) d) (ZMod (3*N))) u)) (0,1))).val := by
  let B := periodUnitHigherSecond J d N hd hN u
  change ((((schemeHomOverToOverHom B : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (projectiveCommGroupScheme (model J)).overObj)^d) ≫
    unitHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).left) ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left = _
  simp only [Over.comp_left,Category.assoc,unitHigherComparisonGroupIso_projection]
  rw [(projectiveCommGroupScheme (model J)).section_pow_left]
  rw [Category.assoc,M.mulByN,← Category.assoc]
  exact M.unit_ordered_second (3*N) (Nat.mul_pos (by decide) hN) u
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unitHigherComparisonGroupIso_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unitHigherComparisonGroupIso_second
