import RequestProject.Vasiu.StandardModularIntegralMatrixResidueThree
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel
import RequestProject.Vasiu.AdjointModThreeScalarCorrection

noncomputable section
namespace VasiuICM
open GeneralLinearTwoFiniteAdeleCompactness

/-- An integral inverse pair gives an actual integral-product GL₂ unit,
not just a collection of integral entries. -/
theorem exists_integralProductMatrix_lift
    (g : GeneralLinearTwoFiniteAdeleMatrixGroup)
    (hg : generalLinearTwoMatrixIntegral g) :
    ∃ z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct,
      Matrix.GeneralLinearGroup.map integralRingHom z = g := by
  obtain ⟨z, hz⟩ := inversePairMatrixUnit_surjective g hg
  exact ⟨{ val := z.val.1, inv := z.val.2,
           val_inv := z.property.1, inv_val := z.property.2 }, hz⟩

/-- Actual away-from-p congruence of an integral matrix implies its native
mod-three reduction is identity. The omitted p-component is recovered from
coprimality, using the already checked scalar integral-multiple theorem. -/
theorem integralProductMatrix_modThree_eq_one_of_away
    {n : Type} [Fintype n] [DecidableEq n]
    (p : ℕ) (hp : p.Prime) (hp3 : p.Coprime 3)
    (z : Matrix.GeneralLinearGroup n RationalFiniteAdeleIntegralProduct)
    (hz : ∀ i j, awayFromPIntegralMultiple p hp 3
      (rationalFiniteAdeleAwayRestriction p hp
        (integralRingHom (z i j) - if i = j then 1 else 0))) :
    Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree z = 1 := by
  apply Units.ext
  ext i j
  change integralFiniteAdeleModThree (z i j) =
    (1 : Matrix n n (ZMod 3)) i j
  rw [Matrix.one_apply]
  let x : RationalFiniteAdeleIntegralProduct := z i j - if i = j then 1 else 0
  have hx : integralRingHom x = integralRingHom (z i j) - if i = j then 1 else 0 := by
    dsimp only [x]
    split_ifs <;> simp only [map_sub, map_one, map_zero]
  have hi : integralRingHom x ∈ rationalFiniteAdeleIntegralSet := ⟨x, rfl⟩
  have hm : finiteAdeleIntegralMultiple 3 (integralRingHom x) :=
    (finiteAdeleIntegralMultiple_iff_away p 3 hp hp3 (by decide) _ hi).mpr
      (by rw [hx]; exact hz i j)
  have hr : integralFiniteAdeleModThree x = 0 :=
    (integralFiniteAdeleModThree_eq_zero_iff_multiple x).mpr hm
  dsimp only [x] at hr
  split_ifs at hr ⊢ <;>
    simpa only [map_sub, map_one, map_zero, sub_eq_zero] using! hr

/-- The actual adjoint away-congruence forces the residue of an integral
GL₂ lift to be a scalar sign. No residue condition is supplied separately. -/
theorem integralProductMatrix_sign_of_adjoint_away
    (p : ℕ) (hp : p.Prime) (hp3 : p.Coprime 3)
    (z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct)
    (hz : ∀ i j, awayFromPIntegralMultiple p hp 3
      (rationalFiniteAdeleAwayRestriction p hp
        (integralRingHom ((GL2Adjoint.representation
          RationalFiniteAdeleIntegralProduct z) i j) - if i = j then 1 else 0))) :
    Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree z = 1 ∨
      -(Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree z) = 1 := by
  apply GL2Adjoint.modThree_sign_correction
  rw [GL2Adjoint.representation_map]
  exact integralProductMatrix_modThree_eq_one_of_away p hp hp3 _ hz

#print axioms exists_integralProductMatrix_lift
#print axioms integralProductMatrix_modThree_eq_one_of_away
#print axioms integralProductMatrix_sign_of_adjoint_away
end VasiuICM
