import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Arithmetic of the elementary shear of actual Drinfeld sections

The coefficient permutation sends `(a,b)` to `(a,k*a+b)`. Its inverse uses
subtraction in `ZMod n`, so the construction works at every nonzero level.
The section identities use the existing represented commutative group.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.DrinfeldIndex

variable {n : ℕ} [NeZero n]

/-- The elementary coefficient shear, with its literal inverse. -/
def shearEquiv (k : ℕ) : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun z := (z.1, (k : ZMod n) * z.1 + z.2)
  invFun z := (z.1, z.2 - (k : ZMod n) * z.1)
  left_inv z := by
    apply Prod.ext
    · rfl
    · change (k : ZMod n) * z.1 + z.2 - (k : ZMod n) * z.1 = z.2
      simp
  right_inv z := by
    apply Prod.ext
    · rfl
    · change (k : ZMod n) * z.1 + (z.2 - (k : ZMod n) * z.1) = z.2
      rw [add_comm, sub_add_cancel]

@[simp] theorem shearEquiv_fst (k : ℕ) (z : ZMod n × ZMod n) :
    (shearEquiv k z).1 = z.1 := rfl

/-- Bounded representatives of the sheared coefficient are the expected residues. -/
theorem shearEquiv_snd_val (k : ℕ) (z : ZMod n × ZMod n) :
    (shearEquiv k z).2.val = (k * z.1.val + z.2.val) % n := by
  change ((k : ZMod n) * z.1 + z.2).val = _
  have hc : ((k * z.1.val + z.2.val : ℕ) : ZMod n) =
      (k : ZMod n) * z.1 + z.2 := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← hc, ZMod.val_natCast]

end VasiuICM.DrinfeldIndex

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

/-- The actual sheared sections evaluate at the elementary sheared coefficients. -/
theorem toAnthropicRelativeGroupLaw_linComb_shear
    (P Q : SchemeHomOver t G.hom) (k a b : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q a b =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q a (k * a + b) := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_linComb, pow_one, mul_pow,
    pow_mul, pow_add, mul_assoc]

/-- Torsion makes the coefficient permutation agree with the literal basis tuple. -/
theorem toAnthropicRelativeGroupLaw_linComb_shear_index
    {n : ℕ} [NeZero n] (P Q : SchemeHomOver t G.hom)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1)
    (k : ℕ) (z : ZMod n × ZMod n) :
    G.toAnthropicRelativeGroupLaw.linCombOver t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q z.1.val z.2.val =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q
        (DrinfeldIndex.shearEquiv k z).1.val
        (DrinfeldIndex.shearEquiv k z).2.val := by
  rw [G.toAnthropicRelativeGroupLaw_linComb_shear,
    DrinfeldIndex.shearEquiv_fst, DrinfeldIndex.shearEquiv_snd_val]
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_linComb]
  rw [pow_eq_pow_mod (k * z.1.val + z.2.val) hQ]

/-- Adding `m Q` to the first section disappears after lowering from `n` to `m`. -/
theorem toAnthropicRelativeGroupLaw_nsmul_shear_lower
    {m n : ℕ} (hmn : m ∣ n) (P Q : SchemeHomOver t G.hom)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
    G.toAnthropicRelativeGroupLaw.nsmul t (n / m)
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 m) =
      G.toAnthropicRelativeGroupLaw.nsmul t (n / m) P := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [G.toAnthropicRelativeGroupLaw_nsmul,
    G.toAnthropicRelativeGroupLaw_linComb, pow_one, mul_pow,
    ← pow_mul, Nat.mul_div_cancel' hmn, hQ, mul_one]

end VasiuICM.CommGroupSchemeOver
