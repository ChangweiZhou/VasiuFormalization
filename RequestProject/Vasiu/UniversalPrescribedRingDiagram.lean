import RequestProject.Vasiu.UniversalPrescribedThreePowerDiagram
import Mathlib.Algebra.Category.Ring.Colimits

/-! Literal coordinate rings and literal transition ring homomorphisms of
the checked prescribed-level diagram. The comparison to the original scheme
diagram is identity on every stage, proved on actual adjacent maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedThreePowerRingDiagram : ℕ ⥤ CommRingCat :=
  Functor.ofSequence
    (X := fun r => CommRingCat.of (prescribedThreePowerAlgebra R r).carrier)
    (fun r => CommRingCat.ofHom (prescribedThreePowerTransition R r).toRingHom)

theorem prescribedThreePowerRingDiagram_succ (r : ℕ) :
    (prescribedThreePowerRingDiagram R).map (homOfLE (Nat.le_succ r)) =
      CommRingCat.ofHom (prescribedThreePowerTransition R r).toRingHom :=
  Functor.ofSequence_map_homOfLE_succ _ r

def prescribedThreePowerSpecComparison : prescribedThreePowerDiagram R ⟶
    (prescribedThreePowerRingDiagram R).op ⋙ Scheme.Spec :=
  NatTrans.ofOpSequence (fun _ => 𝟙 _) (by
    intro r
    change prescribedThreePowerTransitionLE R (Nat.le_succ r) ≫ 𝟙 _ =
      𝟙 _ ≫ Spec.map ((prescribedThreePowerRingDiagram R).map (homOfLE (Nat.le_succ r)))
    rw [Category.comp_id,Category.id_comp,prescribedThreePowerTransitionLE_succ,
      prescribedThreePowerRingDiagram_succ,prescribedThreePowerTransition_spec])

instance prescribedThreePowerSpecComparison_isIso :
    IsIso (prescribedThreePowerSpecComparison R) := by
  letI : ∀ r : ℕᵒᵖ, IsIso ((prescribedThreePowerSpecComparison R).app r) := fun r => by
    change IsIso (𝟙 _)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

def prescribedThreePowerSpecComparisonIso : prescribedThreePowerDiagram R ≅
    (prescribedThreePowerRingDiagram R).op ⋙ Scheme.Spec :=
  asIso (prescribedThreePowerSpecComparison R)

theorem prescribedThreePowerSpecComparisonIso_hom_app (r : ℕᵒᵖ) :
    (prescribedThreePowerSpecComparisonIso R).hom.app r = 𝟙 _ := rfl

theorem prescribedThreePowerSpecComparisonIso_inv_app (r : ℕᵒᵖ) :
    (prescribedThreePowerSpecComparisonIso R).inv.app r = 𝟙 _ := by
  have hh := (prescribedThreePowerSpecComparisonIso R).inv_hom_id_app r
  rw [prescribedThreePowerSpecComparisonIso_hom_app,Category.comp_id] at hh
  exact hh

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerRingDiagram_succ
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerSpecComparisonIso_inv_app
