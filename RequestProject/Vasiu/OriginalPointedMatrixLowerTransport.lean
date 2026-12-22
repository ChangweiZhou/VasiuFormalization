import RequestProject.Vasiu.OriginalPointedMorphismSectionCombinations
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Lowered matrix columns through the same pointed carrier map. The target
sections can be the literal lifted lower-stage sections; no model or marking
comparison is assumed beyond the two displayed generator readbacks. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.AbelianSchemeCore
variable {R : Type} [CommRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
  (H : CommGroupSchemeOver (Spec (.of R))) [IsSeparated H.hom]
  (f : A.carrier ⟶ H.carrier) (hf : f ≫ H.hom = A.hom) (h0 : A.one ≫ f = H.one)
  {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (P Q : SchemeHomOver (𝟙 (Spec (.of R))) A.hom) (r : ℕ)
  (P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) H.hom)
  (htP : (schemeHomOverToOverHom (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r P))^n=1)
  (htQ : (schemeHomOverToOverHom (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r Q))^n=1)
  (hP : (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r P).val ≫ f = P'.val)
  (hQ : (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r Q).val ≫ f = Q'.val)
  (C : Matrix (Fin 2) (Fin 2) (ZMod m)) (B : Matrix (Fin 2) (Fin 2) (ZMod n))
  (hCB : C.map (ZMod.castHom hnm (ZMod n)) = B)
include hf h0 htP htQ hP hQ hCB

theorem pointedMorphism_matrixFirst_lower :
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r
      (A.toCommGroupSchemeOver.matrixFirstSection (𝟙 _) P Q C)).val ≫ f =
      (H.matrixFirstSection (𝟙 _) P' Q' B).val := by
  rw [A.toCommGroupSchemeOver.matrixFirstSection_lower_reduction (𝟙 _) hnm P Q r htP htQ, hCB]
  exact A.pointedMorphism_linComb H f hf h0
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r P)
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r Q)
    P' Q' hP hQ (B 0 0).val (B 1 0).val

theorem pointedMorphism_matrixSecond_lower :
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r
      (A.toCommGroupSchemeOver.matrixSecondSection (𝟙 _) P Q C)).val ≫ f =
      (H.matrixSecondSection (𝟙 _) P' Q' B).val := by
  rw [A.toCommGroupSchemeOver.matrixSecondSection_lower_reduction (𝟙 _) hnm P Q r htP htQ, hCB]
  exact A.pointedMorphism_linComb H f hf h0
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r P)
    (A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) r Q)
    P' Q' hP hQ (B 0 1).val (B 1 1).val

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedMorphism_matrixFirst_lower
#print axioms VasiuICM.AbelianSchemeCore.pointedMorphism_matrixSecond_lower
