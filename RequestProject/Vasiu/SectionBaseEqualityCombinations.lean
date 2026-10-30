import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Change only the proof of a section's base equation. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (.of R))) {T : Scheme.{u}}
  (s t : T ⟶ Spec (.of R)) (h : s=t)

theorem linComb_baseEquality_val (P Q : SchemeHomOver s G.hom) (a b : ℕ) :
    (G.toAnthropicRelativeGroupLaw.linCombOver t
      ⟨P.val,P.property.trans h⟩ ⟨Q.val,Q.property.trans h⟩ a b).val =
    (G.toAnthropicRelativeGroupLaw.linCombOver s P Q a b).val := by
  subst t
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.linComb_baseEquality_val
