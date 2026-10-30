import RequestProject.Vasiu.CyclicDegreeTargetScalarReadbacks

/-! Degree-weighted image is the literal quotient image of the multiplied
source section. This identifies existing definitions, without a new choice. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
theorem cyclicDegreeImageSecond_eq_first_nsmul (d : ℕ)
    (φ : G.overObj ⟶ H.overObj)
    (B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom) :
    G.cyclicDegreeImageSecond H d φ B = G.cyclicImageFirst H φ
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) d B) := by
  unfold cyclicDegreeImageSecond cyclicImageFirst
  rw [G.toAnthropicRelativeGroupLaw_nsmul]
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeImageSecond_eq_first_nsmul
