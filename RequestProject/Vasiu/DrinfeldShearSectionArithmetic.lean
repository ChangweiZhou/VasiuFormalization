import RequestProject.Crystalline.IntrinsicDrinfeldBasisSwap

/-! The actual section arithmetic of the elementary shear (P,Q)↦(P+kQ,Q).
No general linear-group action or replacement of the original sections. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

def shearFirstSection (P Q : SchemeHomOver t G.hom) (k : ℕ) : SchemeHomOver t G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k

def shearIndexEquiv (n k : ℕ) : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun z := (z.1, z.2 + k * z.1)
  invFun z := (z.1, z.2 - k * z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

 theorem linComb_shear_mod {n : ℕ} [NeZero n]
    (P Q : SchemeHomOver t G.hom) (k : ℕ)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (z : ZMod n × ZMod n) :
    G.toAnthropicRelativeGroupLaw.linCombOver t (G.shearFirstSection t P Q k) Q
      z.1.val z.2.val =
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q
      z.1.val (z.2 + k * z.1).val := by
  have hcast : ((k * z.1.val + z.2.val : ℕ) : ZMod n) = z.2 + k * z.1 := by
    simp [add_comm]
  have hv : (k * z.1.val + z.2.val) % n = (z.2 + k * z.1).val := by
    simpa only [ZMod.val_natCast] using! congrArg ZMod.val hcast
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  rw [G.toAnthropicRelativeGroupLaw_linComb, G.toAnthropicRelativeGroupLaw_linComb]
  rw [shearFirstSection, G.toAnthropicRelativeGroupLaw_linComb, pow_one, mul_pow,
    ← pow_mul, mul_assoc, ← pow_add, ← hv, ← pow_eq_pow_mod _ hQ]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.linComb_shear_mod
