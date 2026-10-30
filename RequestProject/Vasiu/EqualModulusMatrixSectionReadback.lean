import RequestProject.Vasiu.ModularMatrixSectionReduction

/-! Literal natural representatives and ordered section columns survive
transport between EQUAL moduli, without any additional torsion premise. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM

theorem equalModulus_cast_val {n m : ℕ} [NeZero n] (h : n=m) (a : ZMod n) :
    (ZMod.castHom (dvd_of_eq h.symm) (ZMod m) a).val = a.val := by
  rw [modularCoefficient_val, ← h, Nat.mod_eq_of_lt (ZMod.val_lt a)]

namespace CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n m : ℕ} [NeZero n] [NeZero m] (h : n=m)
  (P Q : SchemeHomOver t G.hom) (F : Matrix (Fin 2) (Fin 2) (ZMod n))

theorem matrixFirstSection_equalModulus :
    G.matrixFirstSection t P Q (F.map (ZMod.castHom (dvd_of_eq h.symm) (ZMod m))) =
      G.matrixFirstSection t P Q F := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q
    (ZMod.castHom (dvd_of_eq h.symm) (ZMod m) (F 0 0)).val
    (ZMod.castHom (dvd_of_eq h.symm) (ZMod m) (F 1 0)).val = _
  rw [equalModulus_cast_val h, equalModulus_cast_val h]
  rfl

theorem matrixSecondSection_equalModulus :
    G.matrixSecondSection t P Q (F.map (ZMod.castHom (dvd_of_eq h.symm) (ZMod m))) =
      G.matrixSecondSection t P Q F := by
  change G.toAnthropicRelativeGroupLaw.linCombOver t P Q
    (ZMod.castHom (dvd_of_eq h.symm) (ZMod m) (F 0 1)).val
    (ZMod.castHom (dvd_of_eq h.symm) (ZMod m) (F 1 1)).val = _
  rw [equalModulus_cast_val h, equalModulus_cast_val h]
  rfl

end CommGroupSchemeOver
end VasiuICM
#print axioms VasiuICM.equalModulus_cast_val
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_equalModulus
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_equalModulus
