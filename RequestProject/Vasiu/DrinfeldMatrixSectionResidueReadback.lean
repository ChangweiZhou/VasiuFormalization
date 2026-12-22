import RequestProject.Vasiu.ModularMatrixSectionReduction

/-! A matrix acts on a torsion row through its literal lower residue.
Useful for the original index equality without casting a chosen algebra. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
  (P Q : SchemeHomOver t G.hom)
  (hP : (schemeHomOverToOverHom P)^n = 1)
  (hQ : (schemeHomOverToOverHom Q)^n = 1)
  (A : Matrix (Fin 2) (Fin 2) (ZMod m))
include hP hQ

theorem matrixFirstSection_residue_readback :
    G.matrixFirstSection t P Q A =
      G.matrixFirstSection t P Q (A.map (ZMod.castHom hnm (ZMod n))) := by
  have hp : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 P))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hP
  have hq : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 Q))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hQ
  have h := G.modularColumn_lower_readback t hnm P Q 1 hp hq (A 0 0) (A 1 0)
  simpa only [matrixFirstSection, RelativeGroupLaw.nsmul_one_apply, Matrix.map_apply] using! h

theorem matrixSecondSection_residue_readback :
    G.matrixSecondSection t P Q A =
      G.matrixSecondSection t P Q (A.map (ZMod.castHom hnm (ZMod n))) := by
  have hp : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 P))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hP
  have hq : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t 1 Q))^n=1 := by
    simpa only [RelativeGroupLaw.nsmul_one_apply] using! hQ
  have h := G.modularColumn_lower_readback t hnm P Q 1 hp hq (A 0 1) (A 1 1)
  simpa only [matrixSecondSection, RelativeGroupLaw.nsmul_one_apply, Matrix.map_apply] using! h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_residue_readback
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_residue_readback
