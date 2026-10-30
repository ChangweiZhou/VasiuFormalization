import RequestProject.Vasiu.ModularMatrixSectionReduction

/-! Arbitrary matrix columns lower by actual coefficient reduction. This is
not restricted to reduction-kernel matrices. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n m : ℕ} [NeZero n] [NeZero m] (h : n ∣ m)
  (P Q : SchemeHomOver t G.hom) (k : ℕ)
  (hP : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k P))^n=1)
  (hQ : (schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul t k Q))^n=1)
  (A : Matrix (Fin 2) (Fin 2) (ZMod m))

include hP hQ in
theorem matrixFirstSection_lower_reduction :
    G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixFirstSection t P Q A) =
    G.matrixFirstSection t (G.toAnthropicRelativeGroupLaw.nsmul t k P)
      (G.toAnthropicRelativeGroupLaw.nsmul t k Q) (A.map (ZMod.castHom h (ZMod n))) :=
  G.modularColumn_lower_readback t h P Q k hP hQ (A 0 0) (A 1 0)

include hP hQ in
theorem matrixSecondSection_lower_reduction :
    G.toAnthropicRelativeGroupLaw.nsmul t k (G.matrixSecondSection t P Q A) =
    G.matrixSecondSection t (G.toAnthropicRelativeGroupLaw.nsmul t k P)
      (G.toAnthropicRelativeGroupLaw.nsmul t k Q) (A.map (ZMod.castHom h (ZMod n))) :=
  G.modularColumn_lower_readback t h P Q k hP hQ (A 0 1) (A 1 1)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.matrixFirstSection_lower_reduction
#print axioms VasiuICM.CommGroupSchemeOver.matrixSecondSection_lower_reduction
