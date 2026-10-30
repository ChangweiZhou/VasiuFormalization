import RequestProject.Vasiu.AwayPrincipalThreeResidueHom
import RequestProject.Vasiu.ModularCoordinateUnitIndexConverse
import RequestProject.Vasiu.OriginalCompatibleThreeKernelGroup

/-! Every original prescribed invertible level participates in the actual
principal-three away-integral action: the converse unit-index theorem supplies
coprimality, and native residue reduction supplies coherence. No restricted
index system or assumed inverse-limit group comparison is used. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
def originalCompatibleThreeKernelGroupStructure (R : Type) [CommRing R] :
    Group (OriginalCompatibleThreeKernelGroup R) := inferInstance

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance actualArithmeticCompatibleKernelGroup :
    Group (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)
local instance actualArithmeticCompatibleKernelMulOne :
    MulOne (OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing)) :=
  (originalCompatibleThreeKernelGroupStructure ((basePrime p hp).localRing)).toDivInvMonoid.toMonoid.toMulOneClass.toMulOne

def awayPrincipalThreeOriginalIndexResidue
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      OriginalThreeKernel ((basePrime p hp).localRing) i :=
  awayPrincipalThreeResidueHom p hp hp5 i.val.val
    (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) i.property

theorem awayPrincipalThreeOriginalIndexResidue_compatible
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    originalThreeKernelReduce ((basePrime p hp).localRing) h
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 j g) =
        awayPrincipalThreeOriginalIndexResidue p hp hp5 i g := by
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val))
    (awayIntegralMatrixResidue p hp j.val.val _ _
      (awayPrincipalThreeIntegralMatrixHom p hp g)) =
    awayIntegralMatrixResidue p hp i.val.val _ _
      (awayPrincipalThreeIntegralMatrixHom p hp g)
  exact awayIntegralMatrixResidue_reduce p hp i.val.val j.val.val _ _ _ _ h _

def awayPrincipalThreeCompatibleKernelHom :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      OriginalCompatibleThreeKernelGroup ((basePrime p hp).localRing) where
  toFun g := ⟨fun i => awayPrincipalThreeOriginalIndexResidue p hp hp5 i g,
    fun {i j} h => awayPrincipalThreeOriginalIndexResidue_compatible p hp hp5 g h⟩
  map_one' := by
    apply Subtype.ext
    funext i
    exact map_one (awayPrincipalThreeOriginalIndexResidue p hp hp5 i)
  map_mul' g h := by
    apply Subtype.ext
    funext i
    exact map_mul (awayPrincipalThreeOriginalIndexResidue p hp hp5 i) g h

@[simp] theorem awayPrincipalThreeCompatibleKernelHom_eval
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    originalCompatibleThreeKernelEval ((basePrime p hp).localRing) i
      (awayPrincipalThreeCompatibleKernelHom p hp hp5 g) =
      awayPrincipalThreeOriginalIndexResidue p hp hp5 i g := rfl

end VasiuICM
#print axioms VasiuICM.awayPrincipalThreeOriginalIndexResidue_compatible
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelHom
#print axioms VasiuICM.awayPrincipalThreeCompatibleKernelHom_eval
