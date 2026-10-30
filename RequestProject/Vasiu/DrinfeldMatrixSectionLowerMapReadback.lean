import RequestProject.Vasiu.DrinfeldMatrixSectionMapReadback
import RequestProject.Vasiu.DrinfeldMatrixLowerReduction

/-! Exact lowered matrix columns under a change of test scheme. This uses
ordinary section naturality and torsion coefficient reduction, not a pointed
morphism between large actual abelian-scheme structures. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (.of R)))
  {T U : Scheme.{u}} (t : T ⟶ Spec (.of R)) (s : U ⟶ Spec (.of R))
  (f : U ⟶ T) (hf : f ≫ t = s)
  {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (P Q : SchemeHomOver t G.hom) (P' Q' : SchemeHomOver s G.hom) (r : ℕ)
  (hP : f ≫ P.val = (G.toAnthropicRelativeGroupLaw.nsmul s r P').val)
  (hQ : f ≫ Q.val = (G.toAnthropicRelativeGroupLaw.nsmul s r Q').val)
  (htP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul s r P'))^n=1)
  (htQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul s r Q'))^n=1)
  (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (B : Matrix (Fin 2) (Fin 2) (ZMod m))
  (hBA : B.map (ZMod.castHom hnm (ZMod n)) = A)
include hf hP hQ htP htQ hBA

theorem matrixFirst_lower_map_readback :
    f ≫ (G.matrixFirstSection t P Q A).val =
      (G.toAnthropicRelativeGroupLaw.nsmul s r (G.matrixFirstSection s P' Q' B)).val := by
  rw [G.matrixFirstSection_lower_reduction s hnm P' Q' r htP htQ, hBA]
  exact G.linComb_map_readback t s f hf P Q
    (G.toAnthropicRelativeGroupLaw.nsmul s r P')
    (G.toAnthropicRelativeGroupLaw.nsmul s r Q') hP hQ (A 0 0).val (A 1 0).val

theorem matrixSecond_lower_map_readback :
    f ≫ (G.matrixSecondSection t P Q A).val =
      (G.toAnthropicRelativeGroupLaw.nsmul s r (G.matrixSecondSection s P' Q' B)).val := by
  rw [G.matrixSecondSection_lower_reduction s hnm P' Q' r htP htQ, hBA]
  exact G.linComb_map_readback t s f hf P Q
    (G.toAnthropicRelativeGroupLaw.nsmul s r P')
    (G.toAnthropicRelativeGroupLaw.nsmul s r Q') hP hQ (A 0 1).val (A 1 1).val

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirst_lower_map_readback
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecond_lower_map_readback
