import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

/-! Exact weighted image composition from represented section readbacks. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H K L : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]
variable (g : H.overObj ⟶ K.overObj) [IsMonHom g]
variable (h : K.overObj ⟶ L.overObj) (d : ℕ)
variable (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) K.hom)

theorem degreeImage_comp_of_section_readback
    (hQ : schemeHomOverToOverHom Q = (schemeHomOverToOverHom P ≫ f) ≫ g) :
    K.cyclicDegreeImageSecond L d h Q = G.cyclicDegreeImageSecond L d (f ≫ g ≫ h) P := by
  apply (schemeHomOverEquivOverHom (𝟙 _) L.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [cyclicDegreeImageSecond,schemeHomOverToOverHom_overHomToSchemeHomOver]
  rw [hQ]
  simp only [← MonObj.pow_comp,Category.assoc]

theorem image_comp_of_weighted_section_readback
    (hQ : schemeHomOverToOverHom Q = (((schemeHomOverToOverHom P)^d) ≫ f) ≫ g) :
    K.cyclicImageFirst L h Q = G.cyclicDegreeImageSecond L d (f ≫ g ≫ h) P := by
  apply (schemeHomOverEquivOverHom (𝟙 _) L.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  simp only [cyclicImageFirst,cyclicDegreeImageSecond,schemeHomOverToOverHom_overHomToSchemeHomOver]
  rw [hQ]
  simp only [Category.assoc]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.degreeImage_comp_of_section_readback
#print axioms VasiuICM.CommGroupSchemeOver.image_comp_of_weighted_section_readback
