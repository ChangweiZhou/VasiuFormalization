import RequestProject.Vasiu.PositiveDiagonalNativeHigherQuotientComparison

/-! Ordered marked readback on the SAME higher native quotient. The second
output is [d] AFTER the quotient image, exactly its original definition. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativeHigherReadbackElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic
    (StandardModularEllipticLattice.periodPair J)
namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)
variable [NeZero d] (N : ℕ) [NeZero N] (hN : 0 < N) (hd2 : 2 ≤ d)
  (hu : IsUnit ((d*(3*N):ℕ):ℂ))
variable (e : (identityHigherFamily (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).family.carrier ⟶
  projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))
variable (he : (identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left ≫ e = M.hom)

include he in
theorem identityHigherComparison_first :
    (nativeCyclicHigherMarkedFirst (model J) d N hd2 hu
      (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)).val ≫ e =
    (periodNativeFirstSection (positiveDiagonalPeriodHodge J d hd) (3*N)
      (Nat.mul_pos (by decide) hN)).val := by
  change ((identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN).val ≫
    (identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left) ≫ e = _
  rw [Category.assoc,he]
  dsimp only [identityHigherFirst]
  rw [periodNativeFirstSection_readback,periodNativeFirstSection_readback]
  simpa only [Nat.cast_mul] using! M.ordered_first (3*N) (Nat.mul_pos (by decide) hN)

include he in
theorem identityHigherComparison_second :
    (nativeCyclicHigherMarkedSecond (model J) d N hd2 hu
      (identityHigherFirst (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN)
      (identityHigherBasis (J:=J) (d:=d) (hd:=hd) N hN)).val ≫ e =
    (periodNativeSecondSection (positiveDiagonalPeriodHodge J d hd) (3*N)
      (Nat.mul_pos (by decide) hN)).val := by
  let B := identityHigherSecond (J:=J) (d:=d) (hd:=hd) N hN
  change ((((schemeHomOverToOverHom B : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (projectiveCommGroupScheme (model J)).overObj)^d) ≫
    identityHigherHom (J:=J) (d:=d) (hd:=hd) N hN hd2 hu).left) ≫ e = _
  simp only [Over.comp_left,Category.assoc,he]
  rw [(projectiveCommGroupScheme (model J)).section_pow_left]
  rw [Category.assoc,M.mulByN,← Category.assoc]
  dsimp only [B,identityHigherSecond]
  rw [periodNativeSecondSection_readback,periodNativeSecondSection_readback]
  simpa only [Nat.cast_mul] using! M.ordered_second (3*N) (Nat.mul_pos (by decide) hN)
end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherComparison_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.identityHigherComparison_second
