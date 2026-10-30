import RequestProject.Vasiu.NativeCyclicNestedDegreeFirstGeometry
import RequestProject.Vasiu.NativeCyclicNestedDegreeSecondDescent

/-! Literal composite readback and finite étale surjectivity of the actual
same-direction two-step quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
local notation "q₁" => cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb
local notation "q₂" => cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb
local notation "q" => cyclicNestedDegreeCompositeHom R0 W e d N he hd hu A B hb

theorem cyclicNestedDegreeCompositeHom_left : (q).left = (q₁).left ≫ (q₂).left := by
  unfold cyclicNestedDegreeCompositeHom cyclicNestedDegreeFirstHom
  simp only [Over.comp_left,Category.assoc]

theorem cyclicNestedDegreeCompositeHom_finiteEtale_surjective :
    IsFinite (q).left ∧ Etale (q).left ∧ Surjective (q).left := by
  have h₁ := cyclicNestedDegreeFirstHom_finiteEtale_surjective R0 W e d N he hu A B hb
  have h₂ := cyclicNestedDegreeSecondHom_finiteEtale_surjective R0 W e d N he hd hu A B hb
  letI : IsFinite (q₁).left := h₁.1
  letI : Etale (q₁).left := h₁.2.1
  letI : Surjective (q₁).left := h₁.2.2
  letI : IsFinite (q₂).left := h₂.1
  letI : Etale (q₂).left := h₂.2.1
  letI : Surjective (q₂).left := h₂.2.2
  rw [cyclicNestedDegreeCompositeHom_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeCompositeHom_left
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeCompositeHom_finiteEtale_surjective
