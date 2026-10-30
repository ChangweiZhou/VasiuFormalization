import RequestProject.Vasiu.NativeCyclicDegreeImageReadback
import RequestProject.Vasiu.NativeSectionNestedMultiple

/-! An actual multiplication comparison carries degree-weighted quotient
images to the literal double scalar on the original source sections. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (f : G.overObj ⟶ H.overObj) (r : H.carrier ⟶ G.carrier)
variable (d : ℕ) (hr : f.left ≫ r = G.mulByN d)

include hr in
theorem degreeImage_multiplication_comparison
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom) :
    (G.cyclicDegreeImageSecond H d f P).val ≫ r =
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*d) P).val := by
  rw [G.cyclicDegreeImageSecond_eq_first_nsmul]
  change ((G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d P).val ≫ f.left) ≫ r = _
  rw [Category.assoc,hr]
  exact (G.native_nsmul_val (𝟙 _) d
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d P)).symm.trans
    (congrArg (fun Q => Q.val) (G.native_nsmul_nested_product (𝟙 _) d d P))

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.degreeImage_multiplication_comparison
