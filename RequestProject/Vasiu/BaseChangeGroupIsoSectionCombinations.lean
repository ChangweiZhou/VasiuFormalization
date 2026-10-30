import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Linear combinations through an actual base-changed group isomorphism,
with projection equations as explicit tokens. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R B : Type u} [CommRing R] [CommRing B]
  (G : CommGroupSchemeOver (Spec (.of R))) (g : Spec (.of B) ⟶ Spec (.of R))
  (H : CommGroupSchemeOver (Spec (.of B)))
  (e : Grp.mk (G.baseChange g).overObj ≅ Grp.mk H.overObj)

def groupIsoProjectSection (P : SchemeHomOver (𝟙 (Spec (.of B))) H.hom) :
    SchemeHomOver g G.hom :=
  G.baseChangeProjectSection g
    (overHomToSchemeHomOver (schemeHomOverToOverHom P ≫ e.inv.hom.hom))

theorem groupIsoProjectSection_val (P : SchemeHomOver (𝟙 (Spec (.of B))) H.hom) :
    (G.groupIsoProjectSection g H e P).val =
      (P.val ≫ e.inv.hom.hom.left) ≫ pullback.fst G.hom g := rfl

theorem groupIsoProjectSection_linComb
    (P Q : SchemeHomOver (𝟙 (Spec (.of B))) H.hom) (a b : ℕ) :
    G.groupIsoProjectSection g H e (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) =
      G.toAnthropicRelativeGroupLaw.linCombOver g
        (G.groupIsoProjectSection g H e P) (G.groupIsoProjectSection g H e Q) a b := by
  have h : overHomToSchemeHomOver
      (schemeHomOverToOverHom (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) ≫
        e.inv.hom.hom) =
      (G.baseChange g).toAnthropicRelativeGroupLaw.linCombOver (𝟙 _)
        (overHomToSchemeHomOver (schemeHomOverToOverHom P ≫ e.inv.hom.hom))
        (overHomToSchemeHomOver (schemeHomOverToOverHom Q ≫ e.inv.hom.hom)) a b := by
    apply (schemeHomOverEquivOverHom (𝟙 _) (G.baseChange g).hom).injective
    change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
    simp only [schemeHomOverToOverHom_overHomToSchemeHomOver,
      H.toAnthropicRelativeGroupLaw_linComb,
      (G.baseChange g).toAnthropicRelativeGroupLaw_linComb,
      MonObj.mul_comp, MonObj.pow_comp]
  change G.baseChangeProjectSection g _ = _
  rw [h]
  simp only [RelativeGroupLaw.linCombOver, G.baseChangeProjectSection_mul,
    G.baseChangeProjectSection_nsmul]
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.groupIsoProjectSection_linComb
