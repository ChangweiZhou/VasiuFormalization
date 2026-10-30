import RequestProject.Vasiu.NativeWeightedSectionComposition

/-! Exact ordered labels for two same-direction cyclic image operations. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H K L : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]
variable (g : H.overObj ⟶ K.overObj) [IsMonHom g]
variable (h : K.overObj ⟶ L.overObj)
variable (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) K.hom)

theorem image_comp_of_section_readback
    (hQ : schemeHomOverToOverHom Q = (schemeHomOverToOverHom P ≫ f) ≫ g) :
    K.cyclicImageFirst L h Q = G.cyclicImageFirst L (f ≫ g ≫ h) P := by
  apply (schemeHomOverEquivOverHom (𝟙 _) L.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [cyclicImageFirst,schemeHomOverToOverHom_overHomToSchemeHomOver]
  rw [hQ]
  simp only [Category.assoc]

theorem degreeImage_comp_of_weighted_section_readback (e d : ℕ)
    (hQ : schemeHomOverToOverHom Q = (((schemeHomOverToOverHom P)^e) ≫ f) ≫ g) :
    K.cyclicDegreeImageSecond L d h Q = G.cyclicDegreeImageSecond L (e*d) (f ≫ g ≫ h) P := by
  apply (schemeHomOverEquivOverHom (𝟙 _) L.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [cyclicDegreeImageSecond,schemeHomOverToOverHom_overHomToSchemeHomOver]
  rw [hQ]
  simp only [← MonObj.pow_comp,← pow_mul,Category.assoc]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.image_comp_of_section_readback
#print axioms VasiuICM.CommGroupSchemeOver.degreeImage_comp_of_weighted_section_readback
