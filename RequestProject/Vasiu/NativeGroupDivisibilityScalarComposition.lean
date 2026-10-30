import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge

/-! Exact same-base scalar composition for divisibility lowering. This is a
section equality on the original group, not a comparison between models. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

theorem nsmul_divisibility_lower (N M : ℕ) (hNM : N ∣ M)
    (A : SchemeHomOver (𝟙 S) G.hom) :
    G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (M/N) A) =
      G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) M A := by
  apply Subtype.ext
  have he : schemeHomOverToOverHom
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) (M/N) A)) =
      schemeHomOverToOverHom (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) M A) := by
    rw [G.toAnthropicRelativeGroupLaw_nsmul, G.toAnthropicRelativeGroupLaw_nsmul,
      G.toAnthropicRelativeGroupLaw_nsmul, ← pow_mul, Nat.mul_comm (M/N) N,
      Nat.mul_div_cancel' hNM]
  exact congrArg (fun f : Over.mk (𝟙 S) ⟶ G.overObj => f.left) he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.nsmul_divisibility_lower
