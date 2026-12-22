import RequestProject.Vasiu.CyclicDegreeTargetSourceSections
import RequestProject.Crystalline.DrinfeldSectionArithmetic
import RequestProject.Vasiu.CyclicThreeTargetDifferenceIndex

/-! The literal difference of two target source representatives is the source
full-basis section indexed by their exact upper-index difference. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem cyclicDegreeTargetSourceSection_indexHom (d N : ℕ) [NeZero d] [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (z : ZMod N × ZMod N) :
    schemeHomOverToOverHom (G.cyclicDegreeTargetSourceSection d N A B z) =
      G.drinfeldIndexHom (𝟙 S) A B hA hB
        (Multiplicative.ofAdd (DrinfeldIndex.cyclicDegreeUpperIndex d N z)) := by
  apply Over.OverMorphism.ext
  change (G.cyclicDegreeTargetSourceSection d N A B z).val = _
  rw [G.drinfeldIndexHom_left, G.cyclicDegreeTargetSourceSection_upperIndex]

 theorem cyclicDegreeTargetSourceSection_difference (d N : ℕ) [NeZero d] [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(d*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(d*N) = 1)
    (z w : ZMod N × ZMod N) :
    (schemeHomOverToOverHom (G.cyclicDegreeTargetSourceSection d N A B z) *
      (schemeHomOverToOverHom (G.cyclicDegreeTargetSourceSection d N A B w))⁻¹).left =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv
          (DrinfeldIndex.cyclicDegreeUpperIndex d N z - DrinfeldIndex.cyclicDegreeUpperIndex d N w)) := by
  rw [G.cyclicDegreeTargetSourceSection_indexHom d N A B hA hB,
    G.cyclicDegreeTargetSourceSection_indexHom d N A B hA hB]
  have hh := (G.drinfeldIndexHom (𝟙 S) A B hA hB).map_div
    (Multiplicative.ofAdd (DrinfeldIndex.cyclicDegreeUpperIndex d N z))
    (Multiplicative.ofAdd (DrinfeldIndex.cyclicDegreeUpperIndex d N w))
  simp only [div_eq_mul_inv] at hh
  rw [← hh]
  simpa only [sub_eq_add_neg] using!
    G.drinfeldIndexHom_left (𝟙 S) A B hA hB
      (DrinfeldIndex.cyclicDegreeUpperIndex d N z - DrinfeldIndex.cyclicDegreeUpperIndex d N w)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetSourceSection_difference
