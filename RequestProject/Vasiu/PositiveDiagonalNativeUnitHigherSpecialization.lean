import RequestProject.Vasiu.PositiveDiagonalNativeUnitHigherQuotientComparison
import RequestProject.Vasiu.PeriodDiagonalUnitMarking

/-! Exact finite diagonal-unit marking specialization. Both high sections
are literal original period matrix columns and the native Drinfeld basis
is produced. The lowered first-generator receiver is discharged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic IntegralMatrixReduction
local instance nativeUnitHigherSpecializationElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)

def periodUnitHigherFirst (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (u : (ZMod (d*(3*N)))ˣ) :=
  affinePointToSection (model J) (periodLevelMatrixPoint J (d*(3*N))
    (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) (diagonalUnit u) (1,0))
def periodUnitHigherSecond (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (u : (ZMod (d*(3*N)))ˣ) :=
  affinePointToSection (model J) (periodLevelMatrixPoint J (d*(3*N))
    (Nat.mul_pos hd (Nat.mul_pos (by decide) hN)) (diagonalUnit u) (0,1))

theorem periodUnitHigher_basis (J : HodgeDomain) (d N : ℕ) (hd : 0<d) (hN : 0<N)
    (u : (ZMod (d*(3*N)))ˣ) :
    (projectiveCommGroupScheme (model J)).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _)
      (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u) :=
  periodLevelMatrix_isDrinfeldBasis J (d*(3*N)) (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))
    (diagonalUnit u)

theorem periodUnitHigherKernelFirst_readback (J : HodgeDomain) (d N : ℕ)
    (hd : 0<d) (hN : 0<N) (u : (ZMod (d*(3*N)))ˣ) :
    nativeCyclicHigherKernelFirst (model J) N (periodUnitHigherFirst J d N hd hN u) =
      affinePointToSection (model J) (uniformizationAddHom J ((u.val.val:ℂ)/(d:ℂ))) := by
  rw [nativeCyclicHigherKernelFirst,periodUnitHigherFirst,periodDiagonalUnit_first]
  simp only [periodLevelPoint,Int.cast_natCast,Int.cast_zero,zero_mul,add_zero]
  rw [affinePointToSection_nsmul,affinePointToSection_nsmul,← mul_nsmul,Nat.mul_comm N 3]
  simpa only [affinePointToSection_nsmul] using!
    periodNativeSection_lower J d (3*N) hd (Nat.mul_pos (by decide) hN) (u.val.val:ℂ)

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0<d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hN : 0<N) (hd2 : 2≤d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ)) (u : (ZMod (d*(3*N)))ˣ)

abbrev unitHigherFamily := nativeCyclicHigherMarkedFamily (model J) d N hd2 hu
  (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u)
  (periodUnitHigher_basis J d N hd hN u)
abbrev unitHigherHom := nativeCyclicHigherMarkedHom (model J) d N hd2 hu
  (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u)
  (periodUnitHigher_basis J d N hd hN u)

/-- No first-generator readback or comparison premise remains. -/
theorem unitHigherQuotientComparison_nonempty :
    ∃ E : Grp.mk (unitHigherFamily (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).family.toCommGroupSchemeOver.overObj ≅
      Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj,
      (unitHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).left ≫ E.hom.hom.hom.left = M.hom :=
  M.unitHigherQuotient_comparison N hd2 hu
    (periodUnitHigherFirst J d N hd hN u) (periodUnitHigherSecond J d N hd hN u)
    (periodUnitHigher_basis J d N hd hN u) u (periodUnitHigherKernelFirst_readback J d N hd hN u)

def unitHigherComparisonGroupIso := (M.unitHigherQuotientComparison_nonempty N hN hd2 hu u).choose

@[reassoc] theorem unitHigherComparisonGroupIso_projection :
    (unitHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).left ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left = M.hom :=
  (M.unitHigherQuotientComparison_nonempty N hN hd2 hu u).choose_spec

@[reassoc] theorem unitHigherComparisonGroupIso_point (P : (model J).toAffine.Point) :
    ((affinePointToSection (model J) P).val ≫
      (unitHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu u).left) ≫
      (M.unitHigherComparisonGroupIso N hN hd2 hu u).hom.hom.hom.left =
    (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
      (positiveDiagonalPeriodCurvePointHom J d hd P)).val := by
  rw [Category.assoc,unitHigherComparisonGroupIso_projection,M.point]

end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodUnitHigherKernelFirst_readback
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.unitHigherQuotientComparison_nonempty
