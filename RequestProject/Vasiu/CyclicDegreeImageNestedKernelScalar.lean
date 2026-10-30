import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks
import RequestProject.Vasiu.NativeCyclicDegreeImageReadback
import RequestProject.Vasiu.NativeSectionNestedMultiple

/-! The complementary kernel scalar identity on one fixed group map. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem cyclicDegreeImageSecond_nested_kernel (φ : G.overObj ⟶ H.overObj)
    [IsMonHom φ] (d N : ℕ)
    (B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom) :
    H.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
      (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N
        (G.cyclicDegreeImageSecond H d φ B)) =
    G.cyclicImageFirst H φ
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) 3
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (d*N) B)) := by
  rw [G.cyclicDegreeImageSecond_eq_first_nsmul H d φ B,
    G.cyclicImageFirst_nsmul H φ N,
    G.cyclicImageFirst_nsmul H φ 3,
    G.native_nsmul_nested_product (𝟙 _) N d B, Nat.mul_comm N d]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeImageSecond_nested_kernel
