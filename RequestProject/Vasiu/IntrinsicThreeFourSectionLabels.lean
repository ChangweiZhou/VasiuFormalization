import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint
import RequestProject.Vasiu.NineSectionGroupLabels

/-! Four actual nonzero signed-pair representatives in the literal nine
Drinfeld sections: P, Q, P+Q and P-Q. No point-group replacement is used. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {K : Type u} [Field K]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of K)))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom)

def threeFourIndex (k : Fin 4) (b : Bool) : Fin 9 :=
  nineSectionIndexInv (.inr (k,b))

def threeFourSection (k : Fin 4) : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 (Spec (CommRingCat.of K))) P Q
    ((threeFourIndex k false).val / 3) ((threeFourIndex k false).val % 3)

theorem threeFourSection_label (k : Fin 4) :
    (G.threeFourSection P Q k).val =
      G.toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 (Spec (CommRingCat.of K))) P Q
        (threeFourIndex k false) := rfl

theorem threeFourSection_cube
    (hP : (schemeHomOverToOverHom P)^3=1)
    (hQ : (schemeHomOverToOverHom Q)^3=1) (k : Fin 4) :
    (schemeHomOverToOverHom (G.threeFourSection P Q k))^3=1 := by
  rw [threeFourSection, G.toAnthropicRelativeGroupLaw_linComb, mul_pow]
  rw [← pow_mul, Nat.mul_comm _ 3, pow_mul, hP, one_pow,
    ← pow_mul, Nat.mul_comm _ 3, pow_mul, hQ, one_pow, one_mul]

theorem threeFourSection_inverse_label
    (hP : (schemeHomOverToOverHom P)^3=1)
    (hQ : (schemeHomOverToOverHom Q)^3=1) (k : Fin 4) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 (Spec (CommRingCat.of K))) P Q
      (threeFourIndex k true) = (G.threeFourSection P Q k).val ≫ G.inv := by
  have hp2 : (schemeHomOverToOverHom P)^2=(schemeHomOverToOverHom P)⁻¹ :=
    (eq_inv_iff_mul_eq_one).2 (by simpa [pow_succ] using! hP)
  have hq2 : (schemeHomOverToOverHom Q)^2=(schemeHomOverToOverHom Q)⁻¹ :=
    (eq_inv_iff_mul_eq_one).2 (by simpa [pow_succ] using! hQ)
  have hh : schemeHomOverToOverHom
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 (Spec (CommRingCat.of K))) P Q
        ((threeFourIndex k true).val/3) ((threeFourIndex k true).val%3)) =
      (schemeHomOverToOverHom (G.threeFourSection P Q k))⁻¹ := by
    rw [threeFourSection, G.toAnthropicRelativeGroupLaw_linComb,
      G.toAnthropicRelativeGroupLaw_linComb]
    fin_cases k <;> simp [threeFourIndex, nineSectionIndexInv, hp2, hq2] <;> exact _root_.mul_comm _ _
  exact congrArg (fun z : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.overObj => z.left) hh

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.threeFourSection_cube
#print axioms VasiuICM.CommGroupSchemeOver.threeFourSection_inverse_label
