import RequestProject.Vasiu.StandardModularDeckMarkedSwap
import RequestProject.Vasiu.StandardModularLevelThreeUniversalMarkedFamily
import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange
import RequestProject.Vasiu.ProjectiveVariableChangeEquationSections

/-! The actual rational deck substitution exchanges the two prescribed
universal scheme sections. This is S, not the legacy conjugate D action. -/
noncomputable section
namespace VasiuICM.StandardModularDeckMarkedSwap
open AlgebraicGeometry CategoryTheory WeierstrassCubic StandardModularDeckInvolution
open StandardModularIntegralLevelThree
abbrev rationalUniversalPresentation :
    MarkedPresentation StandardModularFineLevelThreeScheme.CoordinateRing :=
  universalMarkedPresentation ℚ
local notation "M" => rationalUniversalPresentation
local instance : rationalUniversalPresentation.curve.IsElliptic := universalCurve_isElliptic ℚ
local notation "N" => MarkedPresentation.map rationalUniversalPresentation sigmaRingHom

def universalProjectiveSwapIso : projectiveScheme (N).curve ≅ projectiveScheme (M).curve :=
  projectiveVariableChangeIsoOfCurveEq (M).curve markedSwapVariableChange (N).curve
    markedSwapVariableChange_curve

@[reassoc] theorem universalProjectiveSwapIso_over :
    universalProjectiveSwapIso.hom ≫ structureMorphism (M).curve = structureMorphism (N).curve :=
  projectiveVariableChangeIsoOfCurveEq_over _ _ _ _

@[reassoc] theorem universalProjectiveSwapIso_origin :
    yOriginSection (N).curve ≫ universalProjectiveSwapIso.hom = yOriginSection (M).curve :=
  projectiveVariableChangeIsoOfCurveEq_origin (M).curve markedSwapVariableChange
    (N).curve markedSwapVariableChange_curve

@[reassoc] theorem universalProjectiveSwapIso_first :
    (N).firstSection ≫ universalProjectiveSwapIso.hom = (M).secondSection := by
  unfold MarkedPresentation.firstSection MarkedPresentation.secondSection universalProjectiveSwapIso
  refine projectiveVariableChangeIsoOfCurveEq_equationSection (M).curve markedSwapVariableChange
    (N).curve markedSwapVariableChange_curve
    (N).marking.xP (N).marking.yP (M).marking.xQ (M).marking.yQ
    (N).isLevel.equation_P (M).isLevel.equation_Q ?_ ?_
  · change (-1 : StandardModularFineLevelThreeScheme.CoordinateRing)^2 * sigmaRingHom 0 +
      StandardModularFineLevelThreeScheme.c = StandardModularFineLevelThreeScheme.c
    simp
  · change (-1 : StandardModularFineLevelThreeScheme.CoordinateRing)^3 * sigmaRingHom 0 +
      (1 * (-1)^2) * sigmaRingHom 0 +
      (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c) =
      StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c
    simp

@[reassoc] theorem universalProjectiveSwapIso_second :
    (N).secondSection ≫ universalProjectiveSwapIso.hom = (M).firstSection := by
  unfold MarkedPresentation.firstSection MarkedPresentation.secondSection universalProjectiveSwapIso
  refine projectiveVariableChangeIsoOfCurveEq_equationSection (M).curve markedSwapVariableChange
    (N).curve markedSwapVariableChange_curve
    (N).marking.xQ (N).marking.yQ (M).marking.xP (M).marking.yP
    (N).isLevel.equation_Q (M).isLevel.equation_P ?_ ?_
  · change (-1 : StandardModularFineLevelThreeScheme.CoordinateRing)^2 *
      sigmaRingHom StandardModularFineLevelThreeScheme.c + StandardModularFineLevelThreeScheme.c = 0
    rw [sigmaRingHom_c]
    ring
  · change (-1 : StandardModularFineLevelThreeScheme.CoordinateRing)^3 *
      sigmaRingHom (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c) +
      (1 * (-1)^2) * sigmaRingHom StandardModularFineLevelThreeScheme.c +
      (StandardModularFineLevelThreeScheme.b + StandardModularFineLevelThreeScheme.c) = 0
    rw [map_add,sigmaRingHom_b,sigmaRingHom_c]
    ring

end VasiuICM.StandardModularDeckMarkedSwap
#print axioms VasiuICM.StandardModularDeckMarkedSwap.universalProjectiveSwapIso_first
#print axioms VasiuICM.StandardModularDeckMarkedSwap.universalProjectiveSwapIso_second
