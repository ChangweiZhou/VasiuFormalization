import RequestProject.Vasiu.CyclicDegreeTargetTorsionLabels

/-! Scalar compatibility on one fixed native group homomorphism. These are
literal section equalities, not a comparison between separately chosen
cyclic quotients. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

theorem cyclicImageFirst_nsmul (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (N : ℕ) (A : SchemeHomOver (𝟙 S) G.hom) :
    H.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N (G.cyclicImageFirst H φ A) =
      G.cyclicImageFirst H φ (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N A) := by
  apply Subtype.ext
  have he : schemeHomOverToOverHom
      (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N (G.cyclicImageFirst H φ A)) =
      schemeHomOverToOverHom
        (G.cyclicImageFirst H φ (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N A)) := by
    simp only [H.toAnthropicRelativeGroupLaw_nsmul, cyclicImageFirst,
      schemeHomOverToOverHom_overHomToSchemeHomOver,
      G.toAnthropicRelativeGroupLaw_nsmul, MonObj.pow_comp]
  exact congrArg (fun f : Over.mk (𝟙 S) ⟶ H.overObj => f.left) he

theorem cyclicDegreeImageSecond_nsmul (d : ℕ)
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (N : ℕ) (B : SchemeHomOver (𝟙 S) G.hom) :
    H.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N (G.cyclicDegreeImageSecond H d φ B) =
      G.cyclicDegreeImageSecond H d φ (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N B) := by
  apply Subtype.ext
  have he : schemeHomOverToOverHom
      (H.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N (G.cyclicDegreeImageSecond H d φ B)) =
      schemeHomOverToOverHom
        (G.cyclicDegreeImageSecond H d φ (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N B)) := by
    simp only [H.toAnthropicRelativeGroupLaw_nsmul, cyclicDegreeImageSecond,
      schemeHomOverToOverHom_overHomToSchemeHomOver,
      G.toAnthropicRelativeGroupLaw_nsmul, ← MonObj.pow_comp, ← pow_mul]
    rw [Nat.mul_comm d N]
  exact congrArg (fun f : Over.mk (𝟙 S) ⟶ H.overObj => f.left) he

theorem nestedThreeLowerSection_power (N : ℕ)
    (A : SchemeHomOver (𝟙 S) G.hom) :
    (schemeHomOverToOverHom A)^(3*N) = schemeHomOverToOverHom
      (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) 3
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 S) N A)) := by
  rw [G.toAnthropicRelativeGroupLaw_nsmul, G.toAnthropicRelativeGroupLaw_nsmul,
    ← pow_mul, Nat.mul_comm N 3]
end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicImageFirst_nsmul
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeImageSecond_nsmul
#print axioms VasiuICM.CommGroupSchemeOver.nestedThreeLowerSection_power
