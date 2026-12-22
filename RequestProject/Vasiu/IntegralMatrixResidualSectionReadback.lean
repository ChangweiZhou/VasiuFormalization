import RequestProject.Vasiu.DrinfeldMatrixSectionArithmetic

/-! Reduction of integral column coefficients commutes with actual section
multiplication. The lower sections have explicit native three-torsion. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM

theorem integralCoefficient_val_mod_three {n : ℕ} [NeZero n] (hn : 3 ∣ n) (a : ℤ) :
    (a : ZMod n).val % 3 = (a : ZMod 3).val := by
  have h := congrArg (ZMod.castHom hn (ZMod 3)) (ZMod.natCast_zmod_val (a : ZMod n))
  simp only [map_natCast,map_intCast] at h
  simpa only [ZMod.val_natCast] using! congrArg ZMod.val h

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
variable {n : ℕ} [NeZero n] (hn : 3 ∣ n)
variable (P Q : SchemeHomOver t G.hom) (d : ℕ)
variable (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d P))^3=1)
variable (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t d Q))^3=1)

include hn hP hQ in
theorem integralColumn_lower_readback (a b : ℤ) :
    G.toAnthropicRelativeGroupLaw.nsmul t d
      (G.toAnthropicRelativeGroupLaw.linCombOver t P Q
        (a : ZMod n).val (b : ZMod n).val) =
    G.toAnthropicRelativeGroupLaw.linCombOver t
      (G.toAnthropicRelativeGroupLaw.nsmul t d P)
      (G.toAnthropicRelativeGroupLaw.nsmul t d Q)
      (a : ZMod 3).val (b : ZMod 3).val := by
  rw [G.toAnthropicRelativeGroupLaw_linComb_nsmul]
  rw [Nat.mul_comm (a : ZMod n).val d,Nat.mul_comm (b : ZMod n).val d]
  rw [← G.toAnthropicRelativeGroupLaw_linComb_scaled]
  rw [G.toAnthropicRelativeGroupLaw_linComb_mod t _ _ hP hQ,
    integralCoefficient_val_mod_three hn a,integralCoefficient_val_mod_three hn b]

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.integralCoefficient_val_mod_three
#print axioms VasiuICM.CommGroupSchemeOver.integralColumn_lower_readback
