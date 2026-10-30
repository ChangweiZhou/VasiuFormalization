import RequestProject.Vasiu.DrinfeldMatrixSectionResidueReadback

/-! Matrix-column readbacks along an actual map of test schemes, including
literal coefficient reduction to the torsion level of the target labels. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T U : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  (u : U ⟶ Spec (CommRingCat.of R)) (f : U ⟶ T) (hf : f ≫ t = u)
  (P Q : SchemeHomOver t G.hom) (P' Q' : SchemeHomOver u G.hom)
  (hP : f ≫ P.val = P'.val) (hQ : f ≫ Q.val = Q'.val)
include hf hP hQ

theorem linComb_map_readback (a b : ℕ) :
    f ≫ (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b).val =
      (G.toAnthropicRelativeGroupLaw.linCombOver u P' Q' a b).val := by
  have hp : schemeHomOverComp f hf P = P' := Subtype.ext hP
  have hq : schemeHomOverComp f hf Q = Q' := Subtype.ext hQ
  have hh : schemeHomOverComp f hf (G.toAnthropicRelativeGroupLaw.linCombOver t P Q a b) =
      G.toAnthropicRelativeGroupLaw.linCombOver u P' Q' a b := by
    simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.mul_natural,
      RelativeGroupLaw.nsmul_natural, hp, hq]
  exact congrArg Subtype.val hh

variable {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (htP : (schemeHomOverToOverHom P')^n = 1)
  (htQ : (schemeHomOverToOverHom Q')^n = 1)
  (A : Matrix (Fin 2) (Fin 2) (ZMod m))
  (B : Matrix (Fin 2) (Fin 2) (ZMod n))
  (hAB : A.map (ZMod.castHom hnm (ZMod n)) = B)
include htP htQ hAB

theorem matrixFirst_map_residue_readback :
    f ≫ (G.matrixFirstSection t P Q B).val = (G.matrixFirstSection u P' Q' A).val := by
  have h := G.matrixFirstSection_residue_readback u hnm P' Q' htP htQ A
  rw [hAB] at h
  exact (G.linComb_map_readback t u f hf P Q P' Q' hP hQ (B 0 0).val (B 1 0).val).trans
    (congrArg Subtype.val h).symm

theorem matrixSecond_map_residue_readback :
    f ≫ (G.matrixSecondSection t P Q B).val = (G.matrixSecondSection u P' Q' A).val := by
  have h := G.matrixSecondSection_residue_readback u hnm P' Q' htP htQ A
  rw [hAB] at h
  exact (G.linComb_map_readback t u f hf P Q P' Q' hP hQ (B 0 1).val (B 1 1).val).trans
    (congrArg Subtype.val h).symm

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirst_map_residue_readback
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecond_map_residue_readback
