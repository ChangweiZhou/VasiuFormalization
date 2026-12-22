import RequestProject.Vasiu.CyclicThreeTargetIndexArithmetic
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels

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

 def cyclicTargetSourceSection (N : ℕ) (A B : SchemeHomOver (𝟙 S) G.hom)
    (z : ZMod N × ZMod N) : SchemeHomOver (𝟙 S) G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) A B z.1.val (3*z.2.val)

 theorem cyclicTargetSourceSection_image (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (N : ℕ) (A B : SchemeHomOver (𝟙 S) G.hom) (z : ZMod N × ZMod N) :
    schemeHomOverToOverHom (G.cyclicTargetSourceSection N A B z) ≫ φ =
      schemeHomOverToOverHom (H.toAnthropicRelativeGroupLaw.linCombOver (𝟙 S)
        (G.cyclicImageFirst H φ A) (G.cyclicImageSecond H φ B) z.1.val z.2.val) := by
  simp only [cyclicTargetSourceSection, G.toAnthropicRelativeGroupLaw_linComb,
    H.toAnthropicRelativeGroupLaw_linComb, cyclicImageFirst, cyclicImageSecond,
    schemeHomOverToOverHom_overHomToSchemeHomOver, MonObj.mul_comp, MonObj.pow_comp,
    pow_mul]

 theorem cyclicTargetSourceSection_upperIndex (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom) (z : ZMod N × ZMod N) :
    (G.cyclicTargetSourceSection N A B z).val =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv (DrinfeldIndex.cyclicTargetUpperIndex N z)) := by
  have hlt : z.1.val < 3*N := lt_of_lt_of_le z.1.val_lt (by omega)
  have hdiv : N ∣ 3*N := dvd_mul_left N 3
  have hd : 3*N/N = 3 := by
    simpa only [Nat.mul_comm] using! (Nat.mul_div_cancel_left 3 (NeZero.pos N))
  simp only [RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod, DrinfeldIndex.cyclicTargetUpperIndex,
    ZMod.val_natCast_of_lt hlt, DrinfeldIndex.lower_val hdiv, hd]
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetSourceSection_image
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetSourceSection_upperIndex
