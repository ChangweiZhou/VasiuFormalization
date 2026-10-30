import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! A literal higher-section readback under a proved pointed morphism gives
the corresponding lower section, without a chosen labeling assumption. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R]
variable (A : AbelianSchemeCore (Spec (CommRingCat.of R))) [SmoothOfRelativeDimension 1 A.hom]
variable (H : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated H.hom]
variable (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom) (h0 : A.one ≫ f = H.one)
variable (P L : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) A.hom)
variable (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) H.hom)
variable (k : ℕ) (hL : A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k P = L)
variable (hP : P.val ≫ f = Q.val)

include hf h0 hL hP in
theorem pointed_lowerSection_readback :
    L.val ≫ f = (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) k Q).val := by
  rw [← hL,CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  rw [Category.assoc,A.pointedMorphism_mulByN H f hf h0,← Category.assoc,hP]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointed_lowerSection_readback
