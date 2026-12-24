import RequestProject.Vasiu.AwayPrincipalLevelOriginalProjectionInvariance
import RequestProject.Vasiu.OriginalPrescribedLimitDiagonalFlat
import RequestProject.Vasiu.FlatDiagonalAutomorphismGraph

/-! Genuine flat action graphs for the ORIGINAL K(i) on the literal limit,
inside the actual self-fibre-product over D_i. No joint coverage or categorical
quotient assertion is supplied here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

def awayPrincipalLevelOriginalLimitGraph
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      pullback (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
        (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i) :=
  pullback.lift (𝟙 _) (awayPrincipalThreeOriginalLimitAction p hp hp5
    (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left
      (by simpa only [Category.id_comp] using!
        (awayPrincipalLevelOriginalLimitAction_projection p hp hp5 i g).symm)

@[reassoc] theorem awayPrincipalLevelOriginalLimitGraph_fst
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    awayPrincipalLevelOriginalLimitGraph p hp hp5 i g ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem awayPrincipalLevelOriginalLimitGraph_snd
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    awayPrincipalLevelOriginalLimitGraph p hp hp5 i g ≫ pullback.snd _ _ =
      (awayPrincipalThreeOriginalLimitAction p hp hp5
        (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left :=
  pullback.lift_snd _ _ _

theorem awayPrincipalLevelOriginalLimitGraph_flat
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
    Flat (awayPrincipalLevelOriginalLimitGraph p hp hp5 i g) := by
  letI : Flat (pullback.diagonal
      (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)) :=
    originalPrescribedDrinfeldLimitProjection_diagonal_flat ((basePrime p hp).localRing) i
  let a := awayPrincipalThreeOriginalLimitAction p hp hp5
    (awayPrincipalLevelToThree p hp i.val.val i.property g)
  letI : IsIso a.asIso.hom.left :=
    show IsIso ((Over.forget _).map a.asIso.hom) from inferInstance
  exact flatDiagonal_automorphismGraph_flat
    (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
    a.asIso.hom.left (awayPrincipalLevelOriginalLimitAction_projection p hp hp5 i g)

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraph_fst
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraph_snd
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraph_flat
