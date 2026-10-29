import RequestProject.Vasiu.UniversalPrescribedThreePowerDiagram

/-! Exact original-family marking readbacks for every arrow of the native
inverse diagram. The exponent is the actual level difference. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem prescribedThreePowerTransitionLE_section
    (a : ∀ r : ℕ, Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier) ⟶
      (universalAbelianScheme R).carrier)
    (ha : ∀ r, prescribedThreePowerTransitionMap R r ≫ a r =
      a (r+1) ≫ (universalAbelianScheme R).toCommGroupSchemeOver.mulByN 3)
    {i j : ℕ} (h : i ≤ j) :
    prescribedThreePowerTransitionLE R h ≫ a i =
      a j ≫ (universalAbelianScheme R).toCommGroupSchemeOver.mulByN (3^(j-i)) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  induction j, h using Nat.le_induction with
  | base => simp only [prescribedThreePowerTransitionLE_refl,Nat.sub_self,pow_zero,
      CommGroupSchemeOver.mulByN_one,Category.id_comp,Category.comp_id]
  | succ j hij ih =>
    rw [prescribedThreePowerTransitionLE_comp R hij (Nat.le_succ j),
      prescribedThreePowerTransitionLE_succ,Category.assoc,ih,← Category.assoc,
      ha,Category.assoc,← G.mulByN_mul]
    have hp : (3:ℕ)*3^(j-i)=3^(j+1-i) := by
      rw [show j+1-i=(j-i)+1 by omega,pow_succ,Nat.mul_comm]
    rw [hp]

theorem prescribedThreePowerTransitionLE_first {i j : ℕ} (h : i ≤ j) :
    prescribedThreePowerTransitionLE R h ≫ (prescribedThreePowerAlgebra R i).first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^(j-i)) (prescribedThreePowerAlgebra R j).first).val := by
  rw [CommGroupSchemeOver.native_nsmul_val]
  apply prescribedThreePowerTransitionLE_section R
    (fun r => (prescribedThreePowerAlgebra R r).first.val)
  intro r
  rw [prescribedThreePowerTransitionMap_first,CommGroupSchemeOver.native_nsmul_val]

theorem prescribedThreePowerTransitionLE_second {i j : ℕ} (h : i ≤ j) :
    prescribedThreePowerTransitionLE R h ≫ (prescribedThreePowerAlgebra R i).second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^(j-i)) (prescribedThreePowerAlgebra R j).second).val := by
  rw [CommGroupSchemeOver.native_nsmul_val]
  apply prescribedThreePowerTransitionLE_section R
    (fun r => (prescribedThreePowerAlgebra R r).second.val)
  intro r
  rw [prescribedThreePowerTransitionMap_second,CommGroupSchemeOver.native_nsmul_val]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionLE_second
