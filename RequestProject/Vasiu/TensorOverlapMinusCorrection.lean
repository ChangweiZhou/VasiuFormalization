import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.LinearCombination

/-! Literal sign check: right-minus-left correction cancels right-minus-left
lift difference when the correction is SUBTRACTED. No descent assumption. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable {B C S : Type u} [CommRing C] [CommRing S] [Algebra C S]

theorem tensorOverlap_minusCorrection (f d g : B → S)
    (hg : ∀ b, g b = f b - d b)
    (hc : ∀ b, (1 : S) ⊗ₜ[C] d b - d b ⊗ₜ[C] (1 : S) =
      (1 : S) ⊗ₜ[C] f b - f b ⊗ₜ[C] (1 : S)) :
    ∀ b, g b ⊗ₜ[C] (1 : S) = 1 ⊗ₜ[C] g b := by
  intro b
  rw [hg b]
  simp only [sub_tmul,tmul_sub]
  linear_combination hc b

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.tensorOverlap_minusCorrection
