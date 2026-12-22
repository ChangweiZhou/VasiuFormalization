import RequestProject.Vasiu.OriginalPointedGroupObjectIso
import RequestProject.Crystalline.DrinfeldSectionArithmetic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal linear-combination readback for a pointed morphism of original
relative-dimension-one abelian schemes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.AbelianSchemeCore
variable {R : Type} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom) (h0 : A.one ≫ f = H.one)
  (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom)
  (P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) H.hom)
  (hP : P.val ≫ f = P'.val) (hQ : Q.val ≫ f = Q'.val)
include hf h0 hP hQ in
theorem pointedMorphism_linComb (a b : ℕ) :
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b).val ≫ f =
      (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P' Q' a b).val := by
  let F : A.toCommGroupSchemeOver.overObj ⟶ H.overObj := Over.homMk f hf
  letI : IsMonHom F := A.pointedMorphism_isMonHom H f hf h0
  have hp : schemeHomOverToOverHom P ≫ F = schemeHomOverToOverHom P' := by
    apply Over.OverMorphism.ext
    exact hP
  have hq : schemeHomOverToOverHom Q ≫ F = schemeHomOverToOverHom Q' := by
    apply Over.OverMorphism.ext
    exact hQ
  have hh : schemeHomOverToOverHom
      (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) ≫ F =
      schemeHomOverToOverHom (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P' Q' a b) := by
    rw [A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw_linComb,
      H.toAnthropicRelativeGroupLaw_linComb]
    simp only [MonObj.mul_comp, MonObj.pow_comp, hp, hq]
  exact congrArg (fun k => k.left) hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedMorphism_linComb
