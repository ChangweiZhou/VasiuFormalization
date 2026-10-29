import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-! Canonical identification of the overlap of the two source base-change
charts with the source pulled back to the actual base overlap. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S U V : Scheme.{u}} (p : X ⟶ S) (a : U ⟶ S) (b : V ⟶ S)

def sourceChartOverlapIso :
    pullback (pullback.fst p a) (pullback.fst p b) ≅
      pullback p (pullback.fst a b ≫ a) :=
  pullbackRightPullbackFstIso p b (pullback.fst p a) ≪≫
    pullback.congrHom pullback.condition rfl ≪≫ pullbackAssoc p a a b

@[reassoc] theorem sourceChartOverlapIso_inv_left_fst :
    (sourceChartOverlapIso p a b).inv ≫
      pullback.fst (pullback.fst p a) (pullback.fst p b) ≫ pullback.fst p a =
      pullback.fst p (pullback.fst a b ≫ a) := by
  simp [sourceChartOverlapIso,Category.assoc]

@[reassoc] theorem sourceChartOverlapIso_inv_left_snd :
    (sourceChartOverlapIso p a b).inv ≫
      pullback.fst (pullback.fst p a) (pullback.fst p b) ≫ pullback.snd p a =
      pullback.snd p (pullback.fst a b ≫ a) ≫ pullback.fst a b := by
  simp [sourceChartOverlapIso,Category.assoc]

@[reassoc] theorem sourceChartOverlapIso_inv_right_fst :
    (sourceChartOverlapIso p a b).inv ≫
      pullback.snd (pullback.fst p a) (pullback.fst p b) ≫ pullback.fst p b =
      pullback.fst p (pullback.fst a b ≫ a) := by
  simp [sourceChartOverlapIso,Category.assoc]

@[reassoc] theorem sourceChartOverlapIso_inv_right_snd :
    (sourceChartOverlapIso p a b).inv ≫
      pullback.snd (pullback.fst p a) (pullback.fst p b) ≫ pullback.snd p b =
      pullback.snd p (pullback.fst a b ≫ a) ≫ pullback.snd a b := by
  simp [sourceChartOverlapIso,Category.assoc]

end VasiuICM
#print axioms VasiuICM.sourceChartOverlapIso
#print axioms VasiuICM.sourceChartOverlapIso_inv_left_fst
#print axioms VasiuICM.sourceChartOverlapIso_inv_left_snd
#print axioms VasiuICM.sourceChartOverlapIso_inv_right_fst
#print axioms VasiuICM.sourceChartOverlapIso_inv_right_snd
