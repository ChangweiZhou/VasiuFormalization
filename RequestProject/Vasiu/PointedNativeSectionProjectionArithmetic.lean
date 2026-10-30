import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Opaque projection arithmetic for an actual pointed coefficient isomorphism. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
variable {B : Type u} [CommRing B]
  (A : AbelianSchemeCore (Spec (CommRingCat.of B)))
  [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver (Spec (CommRingCat.of B))) [IsSeparated H.hom]
  (e : A.carrier ≅ H.carrier) (he : e.hom ≫ H.hom = A.hom)
  (hp : A.one ≫ e.hom = H.one)

def pointedNativeSection (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of B))) A.hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of B))) H.hom :=
  ⟨P.val ≫ e.hom,by rw [Category.assoc,he,P.property]⟩

theorem pointedNativeSection_projection {X : Scheme.{u}} (r : A.carrier ⟶ X)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of B))) A.hom) :
    (A.pointedNativeSection H e he P).val ≫ (e.inv ≫ r) = P.val ≫ r := by
  change (P.val ≫ e.hom) ≫ (e.inv ≫ r) = _
  simp only [Category.assoc,Iso.hom_inv_id_assoc]

include hp in
theorem pointedNativeSection_nsmul_projection {X : Scheme.{u}} (r : A.carrier ⟶ X)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of B))) A.hom) (k : ℕ) :
    (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k
      (A.pointedNativeSection H e he P)).val ≫ (e.inv ≫ r) =
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P).val ≫ r := by
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  change ((P.val ≫ e.hom) ≫ H.mulByN k) ≫ (e.inv ≫ r) = _
  have hm := A.pointedMorphism_mulByN H e.hom he hp k
  calc
    _ = P.val ≫ (e.hom ≫ H.mulByN k) ≫ e.inv ≫ r := by simp only [Category.assoc]
    _ = P.val ≫ (A.toCommGroupSchemeOver.mulByN k ≫ e.hom) ≫ e.inv ≫ r := by rw [← hm]
    _ = _ := by simp only [Category.assoc,Iso.hom_inv_id_assoc]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedNativeSection_projection
#print axioms VasiuICM.AbelianSchemeCore.pointedNativeSection_nsmul_projection
