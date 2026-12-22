import RequestProject.Vasiu.UniversalPrescribedTransitionFinite
import RequestProject.Vasiu.UniversalPrescribedTransitionSurjective
import Mathlib.CategoryTheory.Functor.OfSequence

/-! The actual prescribed-level schemes form a native natural-number inverse
system. Its arrows are precisely iterates of the constructed transitions.
The coefficient-base natural transformation is proved from their literal
algebra-map readbacks; no étale or extension-property assertion is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedThreePowerDiagram : ℕᵒᵖ ⥤ Scheme :=
  Functor.ofOpSequence
    (X := fun r => Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier))
    (prescribedThreePowerTransitionMap R)

def prescribedThreePowerTransitionLE {i j : ℕ} (h : i ≤ j) :
    Spec (CommRingCat.of (prescribedThreePowerAlgebra R j).carrier) ⟶
      Spec (CommRingCat.of (prescribedThreePowerAlgebra R i).carrier) :=
  (prescribedThreePowerDiagram R).map (homOfLE h).op

theorem prescribedThreePowerTransitionLE_refl (i : ℕ) :
    prescribedThreePowerTransitionLE R (le_refl i) = 𝟙 _ := by
  change (prescribedThreePowerDiagram R).map (𝟙 (op i)) = _
  exact (prescribedThreePowerDiagram R).map_id _

theorem prescribedThreePowerTransitionLE_succ (i : ℕ) :
    prescribedThreePowerTransitionLE R (Nat.le_succ i) = prescribedThreePowerTransitionMap R i := by
  exact Functor.ofOpSequence_map_homOfLE_succ _ i

theorem prescribedThreePowerTransitionLE_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    prescribedThreePowerTransitionLE R (hij.trans hjk) =
      prescribedThreePowerTransitionLE R hjk ≫ prescribedThreePowerTransitionLE R hij := by
  change (prescribedThreePowerDiagram R).map _ =
    (prescribedThreePowerDiagram R).map _ ≫ (prescribedThreePowerDiagram R).map _
  rw [← Functor.map_comp]
  congr 1

def prescribedThreePowerDiagramToBase : prescribedThreePowerDiagram R ⟶
    (Functor.const (ℕᵒᵖ)).obj (Spec (CommRingCat.of (CoordinateRing R))) :=
  NatTrans.ofOpSequence (fun i => (prescribedThreePowerAlgebra R i).baseMap) (by
    intro i
    change prescribedThreePowerTransitionLE R (Nat.le_succ i) ≫
        (prescribedThreePowerAlgebra R i).baseMap =
      (prescribedThreePowerAlgebra R (i+1)).baseMap ≫ 𝟙 _
    rw [prescribedThreePowerTransitionLE_succ,Category.comp_id]
    exact prescribedThreePowerTransitionMap_over R i)

theorem prescribedThreePowerTransitionLE_over {i j : ℕ} (h : i ≤ j) :
    prescribedThreePowerTransitionLE R h ≫ (prescribedThreePowerAlgebra R i).baseMap =
      (prescribedThreePowerAlgebra R j).baseMap := by
  have hh := (prescribedThreePowerDiagramToBase R).naturality (homOfLE h).op
  change prescribedThreePowerTransitionLE R h ≫ (prescribedThreePowerAlgebra R i).baseMap =
    (prescribedThreePowerAlgebra R j).baseMap ≫ 𝟙 _ at hh
  simpa only [Category.comp_id] using! hh

theorem prescribedThreePowerTransitionLE_finite_surjective {i j : ℕ} (h : i ≤ j) :
    IsFinite (prescribedThreePowerTransitionLE R h) ∧
      Surjective (prescribedThreePowerTransitionLE R h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [prescribedThreePowerTransitionLE_refl]
    exact ⟨inferInstance,inferInstance⟩
  | succ j hij ih =>
    rw [prescribedThreePowerTransitionLE_comp R hij (Nat.le_succ j),
      prescribedThreePowerTransitionLE_succ]
    letI : IsFinite (prescribedThreePowerTransitionLE R hij) := ih.1
    letI : Surjective (prescribedThreePowerTransitionLE R hij) := ih.2
    letI : IsFinite (prescribedThreePowerTransitionMap R j) :=
      prescribedThreePowerTransitionMap_isFinite R j
    letI : Surjective (prescribedThreePowerTransitionMap R j) :=
      prescribedThreePowerTransitionMap_surjective R j
    exact ⟨inferInstance,inferInstance⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_succ
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_comp
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_finite_surjective
