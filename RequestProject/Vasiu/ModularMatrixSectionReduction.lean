import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Exact native section multiplication commutes with modular coefficient
reduction; no prime or field assumption on either residue ring. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM

theorem modularCoefficient_val {n m : ℕ} [NeZero m] (h : n ∣ m) (a : ZMod m) :
    (ZMod.castHom h (ZMod n) a).val = a.val % n := by
  simp only [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
variable {n m : ℕ} [NeZero n] [NeZero m] (h : n ∣ m)
variable (P Q : SchemeHomOver t G.hom) (d : ℕ)
variable (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d P))^n=1)
variable (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d Q))^n=1)

include hP hQ in
theorem modularColumn_lower_readback (a b : ZMod m) :
    G.toAnthropicRelativeGroupLaw.nsmul t d
      (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a.val b.val) =
    G.toAnthropicRelativeGroupLaw.linCombOver t
      (G.toAnthropicRelativeGroupLaw.nsmul t d P)
      (G.toAnthropicRelativeGroupLaw.nsmul t d Q)
      (ZMod.castHom h (ZMod n) a).val (ZMod.castHom h (ZMod n) b).val := by
  rw [G.toAnthropicRelativeGroupLaw_linComb_nsmul]
  rw [Nat.mul_comm a.val d,Nat.mul_comm b.val d]
  rw [← G.toAnthropicRelativeGroupLaw_linComb_scaled]
  rw [G.toAnthropicRelativeGroupLaw_linComb_mod t _ _ hP hQ,
    modularCoefficient_val h a,modularCoefficient_val h b]

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.modularCoefficient_val
#print axioms VasiuICM.CommGroupSchemeOver.modularColumn_lower_readback
