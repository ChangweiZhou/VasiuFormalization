import RequestProject.Vasiu.CyclicDegreeTargetIndexArithmetic
import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabels

/-! Literal source representatives of the target labels and their images
under the actual native group homomorphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 def cyclicDegreeTargetSourceSection (d N : ℕ) (A B : SchemeHomOver (𝟙 S) G.hom)
    (z : ZMod N × ZMod N) : SchemeHomOver (𝟙 S) G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) A B z.1.val (d*z.2.val)

 theorem cyclicDegreeTargetSourceSection_image (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (d N : ℕ) (A B : SchemeHomOver (𝟙 S) G.hom) (z : ZMod N × ZMod N) :
    schemeHomOverToOverHom (G.cyclicDegreeTargetSourceSection d N A B z) ≫ φ =
      schemeHomOverToOverHom (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S)
        (G.cyclicImageFirst H φ A) (G.cyclicDegreeImageSecond H d φ B) z.1.val z.2.val) := by
  simp only [cyclicDegreeTargetSourceSection, G.toAnthropicRelativeGroupLaw_linComb,
    H.toAnthropicRelativeGroupLaw_linComb, cyclicImageFirst, cyclicDegreeImageSecond,
    schemeHomOverToOverHom_overHomToSchemeHomOver, MonObj.mul_comp, MonObj.pow_comp,
    pow_mul]

 theorem cyclicDegreeTargetSourceSection_upperIndex (d N : ℕ) [NeZero d] [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom) (z : ZMod N × ZMod N) :
    (G.cyclicDegreeTargetSourceSection d N A B z).val =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv (DrinfeldIndex.cyclicDegreeUpperIndex d N z)) := by
  have hle : N ≤ d*N := calc
    N = 1*N := by simp
    _ ≤ d*N := Nat.mul_le_mul_right N (NeZero.pos d)
  have hlt : z.1.val < d*N := lt_of_lt_of_le z.1.val_lt hle
  have hdiv : N ∣ d*N := dvd_mul_left N d
  have hd : d*N/N = d := by
    simpa only [Nat.mul_comm] using! (Nat.mul_div_cancel_left d (NeZero.pos N))
  simp only [RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod, DrinfeldIndex.cyclicDegreeUpperIndex,
    ZMod.val_natCast_of_lt hlt, DrinfeldIndex.lower_val hdiv, hd]
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetSourceSection_image
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetSourceSection_upperIndex
